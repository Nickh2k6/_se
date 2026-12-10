# 逐步讀取 HTTP 回應，拆成狀態行、標頭和內容，並判斷何時可以停止接收。
import re
from collections import namedtuple
from io import BytesIO

from utils import debug_http_head, debug_print

Response = namedtuple("Response", [
    "status_code", "reason", "headers", "body", "raw_head"
])

REDIRECT_STATUS_CODES = frozenset({301, 302, 303, 307, 308})


class ResponseError(ValueError):
    pass


class IncompleteResponseError(ResponseError):
    pass


# 緩衝區是暫存尚未處理的位元組。網路每次交來多少資料，和 HTTP 每行多長無關。
class _ResponseReader:
    def __init__(self, read_chunk):
        self.read_chunk = read_chunk
        self.buffer = bytearray()

    def read_line(self):
        # CRLF（\r\n）是行尾。找到行尾才取出這行，後面的標頭或內容留在緩衝區。
        search_from = 0
        while True:
            line_end = self.buffer.find(b"\r\n", search_from)
            if line_end >= 0:
                line = bytes(self.buffer[:line_end])
                del self.buffer[:line_end + 2]
                return line
            # 下一輪從舊資料的最後一個位元組找起。\r 和 \n 可能剛好分在兩批資料。
            search_from = max(0, len(self.buffer) - 1)
            chunk = self.read_chunk()
            if not chunk:
                raise IncompleteResponseError("Response ended before the next CRLF")
            self.buffer.extend(chunk)

    def read_up_to(self, size):
        # 優先取緩衝區裡的資料，取空了才繼續讀。size 是這次最多可取的位元組數。
        if not self.buffer:
            self.buffer.extend(self.read_chunk())
        if size is None:
            size = len(self.buffer)
        chunk = bytes(self.buffer[:size])
        del self.buffer[:size]
        return chunk

    def copy_body(self, body, length, on_progress, total=None):
        # 固定長度時讀滿 length 就結束。length 是 None 時，讀到對方關閉連線才停。
        remaining = length
        while remaining != 0:
            chunk = self.read_up_to(remaining)
            if not chunk:
                if remaining is not None:
                    # 已知還差幾個位元組，這時收到 b"" 代表內容提早中斷。
                    raise IncompleteResponseError(
                        f"Response body ended with {remaining} bytes left to read"
                    )
                break
            body.extend(chunk)
            if remaining is not None:
                remaining -= len(chunk)
            if on_progress:
                # 交給進度函式的是整份回應累積的內容長度，包含先前已讀完的分段。
                on_progress(len(body), total)

    def read_chunk_ending(self):
        # 內容之後固定有兩個行尾位元組，各自可能來自不同次讀取。
        ending = self.read_up_to(2)
        if len(ending) == 1:
            ending += self.read_up_to(1)
        if len(ending) < 2:
            raise IncompleteResponseError("Response ended before the chunk CRLF")
        if ending != b"\r\n":
            raise ResponseError("Missing CRLF after chunk data")


def parse(raw_bytes, method="GET"):
    # 把現成的位元組當成可逐步讀取的來源，讓範例和網路回應共用同一個解析器。
    source = BytesIO(raw_bytes)
    return read_response(lambda: source.read(8192), method)


def read_response(read_chunk, method="GET", on_progress=None):
    reader = _ResponseReader(read_chunk)

    # 100 Continue 等中間回應之後，還會有一份正式回應。
    while True:
        lines = [reader.read_line()]
        # 第一行是狀態行。接著把標頭存入清單，直到讀到代表標頭結束的空行。
        while (line := reader.read_line()):
            lines.append(line)
        status_code, reason, headers = _parse_head(lines)
        raw_head = b"\r\n".join(lines)
        debug_http_head("<", raw_head)
        # 101 表示切換協定，此工具讀完它的 HTTP 標頭就停止。
        if not 100 <= status_code < 200 or status_code == 101:
            break
        debug_print(f"* Interim response: {status_code}")

    # 先依請求方法和狀態碼判斷有無內容，再看標頭決定要讀多少。
    # 例如 HEAD 的 Content-Length 可描述對應 GET 的內容長度，因此 HEAD 不讀內容。
    body = bytearray()
    if method.upper() == "HEAD" or status_code in (101, 204, 304):
        debug_print("* Body framing: no body")
    elif "transfer-encoding" in headers:
        # Transfer-Encoding 和 Content-Length 同時出現會讓回應終點不明確，視為格式錯誤。
        if "content-length" in headers:
            raise ResponseError("Response has both Transfer-Encoding and Content-Length")
        if headers["transfer-encoding"].lower() != "chunked":
            raise ResponseError("Unsupported Transfer-Encoding")
        debug_print("* Body framing: Transfer-Encoding: chunked")
        _read_chunked(reader, body, on_progress)
    elif "content-length" in headers:
        length = _content_length(headers["content-length"])
        debug_print(f"* Body framing: Content-Length: {length}")
        reader.copy_body(body, length, on_progress, total=length)
    else:
        debug_print("* Body framing: connection close")
        reader.copy_body(body, None, on_progress)

    debug_print(f"* Response body: {len(body)} bytes")
    return Response(status_code, reason, headers, bytes(body), raw_head)


def _parse_head(lines):
    # 將狀態行拆成 HTTP 版本、數字狀態碼和後方的文字說明。
    status_line = lines[0].decode("latin-1")
    parts = status_line.split(" ", 2)
    if len(parts) < 2 or not re.fullmatch(r"HTTP/1\.[01]", parts[0]):
        raise ResponseError(f"Malformed status line: {status_line}")
    if not re.fullmatch(r"[1-5][0-9]{2}", parts[1]):
        raise ResponseError(f"Invalid status code: {parts[1]}")

    status_code = int(parts[1])
    reason = parts[2] if len(parts) == 3 else ""
    # HTTP 標頭名稱不分大小寫，存成小寫方便查找。重複的長度或編碼欄位先合併，供後續驗證。
    headers = {}
    for line in lines[1:]:
        key, separator, value = line.decode("latin-1").partition(":")
        if not separator:
            raise ResponseError("Malformed response header")
        name = key.strip().lower()
        if name in ("content-length", "transfer-encoding") and name in headers:
            headers[name] += ", " + value.strip()
        else:
            headers[name] = value.strip()
    return status_code, reason, headers


def _content_length(value):
    # 一個或多個長度值都必須是十進位數字。重複值轉成整數後也必須相同。
    lengths = [part.strip() for part in value.split(",")]
    if any(not re.fullmatch(r"[0-9]+", length) for length in lengths):
        raise ResponseError("Invalid Content-Length")
    try:
        sizes = {int(length) for length in lengths}
    except ValueError as error:
        raise ResponseError("Invalid Content-Length") from error
    if len(sizes) != 1:
        raise ResponseError("Conflicting Content-Length values")
    return sizes.pop()


def _read_chunked(reader, body, on_progress):
    # 每段先讀十六進位長度，再讀該段內容與結尾的 CRLF。
    while True:
        # 例如 A;example=1 的 A 代表 10 個位元組，分號後是額外的分段資訊。
        size_field = reader.read_line().split(b";", 1)[0].strip()
        if not re.fullmatch(rb"[0-9a-fA-F]+", size_field):
            raise ResponseError("Invalid chunk size")
        size = int(size_field, 16)
        debug_print(f"* Chunk size: {size} bytes")
        if size == 0:
            # 零長度區塊之後可能有尾端標頭，空行代表整份回應結束。
            while reader.read_line():
                pass
            return
        # 只把內容接進 body，分段長度和行尾是傳輸用的標記。
        reader.copy_body(body, size, on_progress)
        reader.read_chunk_ending()


def is_redirect(response):
    return response.status_code in REDIRECT_STATUS_CODES


def get_redirect_url(response):
    return response.headers.get("location")


if __name__ == "__main__":
    print("=== Test 1: Simple response ===")
    raw = (
        b"HTTP/1.1 200 OK\r\n"
        b"Content-Type: text/plain\r\n"
        b"Content-Length: 5\r\n"
        b"\r\n"
        b"hello"
    )
    resp = parse(raw)
    print("Status:", resp.status_code, resp.reason)
    print("Headers:", resp.headers)
    print("Body:", repr(resp.body))
    assert resp.status_code == 200
    assert resp.body == b"hello"
    print("PASS\n")

    print("=== Test 2: Chunked response ===")
    raw = (
        b"HTTP/1.1 200 OK\r\n"
        b"Transfer-Encoding: chunked\r\n"
        b"\r\n"
        b"5\r\n"
        b"hello\r\n"
        b"6\r\n"
        b" world\r\n"
        b"0\r\n"
        b"\r\n"
    )
    resp = parse(raw)
    print("Status:", resp.status_code)
    print("Body:", repr(resp.body))
    assert resp.body == b"hello world"
    print("PASS\n")

    print("=== Test 3: No body (204) ===")
    raw = (
        b"HTTP/1.1 204 No Content\r\n"
        b"\r\n"
    )
    resp = parse(raw)
    print("Status:", resp.status_code)
    print("Body:", repr(resp.body))
    assert resp.body == b""
    print("PASS\n")

    print("=== Test 4: Incomplete response ===")
    raw = b"HTTP/1.1 200 OK\r\nContent-Type"
    try:
        parse(raw)
    except IncompleteResponseError:
        pass
    else:
        raise AssertionError("Expected an incomplete response")
    print("PASS\n")

    print("=== Test 5: Case-insensitive headers ===")
    raw = (
        b"HTTP/1.1 200 OK\r\n"
        b"Content-Type: text/html\r\n"
        b"X-Custom-Header: value\r\n"
        b"\r\n"
    )
    resp = parse(raw)
    assert "content-type" in resp.headers
    assert "x-custom-header" in resp.headers
    print("PASS\n")

    print("All tests passed.")
