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


class _ResponseReader:
    def __init__(self, read_chunk):
        self.read_chunk = read_chunk
        self.buffer = bytearray()

    def read_line(self):
        # 標頭或分段長度可能跨好幾次 recv，保留還沒用到的資料。
        search_from = 0
        while True:
            line_end = self.buffer.find(b"\r\n", search_from)
            if line_end >= 0:
                line = bytes(self.buffer[:line_end])
                del self.buffer[:line_end + 2]
                return line
            search_from = max(0, len(self.buffer) - 1)
            chunk = self.read_chunk()
            if not chunk:
                raise IncompleteResponseError("Response ended before the next CRLF")
            self.buffer.extend(chunk)

    def read_up_to(self, size):
        if not self.buffer:
            self.buffer.extend(self.read_chunk())
        if size is None:
            size = len(self.buffer)
        chunk = bytes(self.buffer[:size])
        del self.buffer[:size]
        return chunk

    def copy_body(self, body, length, on_progress, total=None):
        remaining = length
        while remaining != 0:
            chunk = self.read_up_to(remaining)
            if not chunk:
                if remaining is not None:
                    raise IncompleteResponseError(
                        f"Response body ended with {remaining} bytes left to read"
                    )
                break
            body.extend(chunk)
            if remaining is not None:
                remaining -= len(chunk)
            if on_progress:
                on_progress(len(body), total)

    def read_chunk_ending(self):
        ending = self.read_up_to(2)
        if len(ending) == 1:
            ending += self.read_up_to(1)
        if len(ending) < 2:
            raise IncompleteResponseError("Response ended before the chunk CRLF")
        if ending != b"\r\n":
            raise ResponseError("Missing CRLF after chunk data")


def parse(raw_bytes, method="GET"):
    source = BytesIO(raw_bytes)
    return read_response(lambda: source.read(8192), method)


def read_response(read_chunk, method="GET", on_progress=None):
    reader = _ResponseReader(read_chunk)

    # 100 Continue 等中間回應之後，還會有一份正式回應。
    while True:
        lines = [reader.read_line()]
        while (line := reader.read_line()):
            lines.append(line)
        status_code, reason, headers = _parse_head(lines)
        raw_head = b"\r\n".join(lines)
        debug_http_head("<", raw_head)
        if not 100 <= status_code < 200 or status_code == 101:
            break
        debug_print(f"* Interim response: {status_code}")

    body = bytearray()
    if method.upper() == "HEAD" or status_code in (101, 204, 304):
        debug_print("* Body framing: no body")
    elif "transfer-encoding" in headers:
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
    status_line = lines[0].decode("latin-1")
    parts = status_line.split(" ", 2)
    if len(parts) < 2 or not re.fullmatch(r"HTTP/1\.[01]", parts[0]):
        raise ResponseError(f"Malformed status line: {status_line}")
    if not re.fullmatch(r"[1-5][0-9]{2}", parts[1]):
        raise ResponseError(f"Invalid status code: {parts[1]}")

    status_code = int(parts[1])
    reason = parts[2] if len(parts) == 3 else ""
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
