# 依照 HTTP/1.1 的格式，把方法、目標、標頭和內容串成可送出的位元組。
from url_parser import format_host

DEFAULT_USER_AGENT = "mycurl/1.0"


def build(method, url_parts, user_headers=None, body=None, content_type=None):
    headers = {}

    # 請求行使用路徑和查詢參數。主機另放在 Host 標頭，供伺服器判斷要處理哪個站點。
    path = url_parts.path
    if url_parts.query:
        path = "{}?{}".format(path, url_parts.query)

    headers["Host"] = format_host(url_parts)

    # User-Agent 告訴伺服器客戶端名稱，Connection: close 表示這次交換完就關閉連線。
    headers["User-Agent"] = DEFAULT_USER_AGENT
    headers["Connection"] = "close"

    if body is not None:
        # Content-Length 是編碼後的位元組數。例如 UTF-8 的「金門」是 6 個位元組。
        if isinstance(body, str):
            body = body.encode("utf-8")
        headers["Content-Length"] = str(len(body))
        if content_type is None and method.upper() != "GET":
            content_type = "application/x-www-form-urlencoded"
        if content_type:
            headers["Content-Type"] = content_type

    # 最後套用使用者指定的標頭。與預設名稱完全相同時，會覆蓋預設值。
    if user_headers:
        for key, value in user_headers:
            headers[key] = value

    # CRLF 是 HTTP 的換行符號 \r\n。標頭後再加一個 CRLF 形成空行，標記內容的起點。
    request_line = "{} {} HTTP/1.1\r\n".format(method.upper(), path)
    header_lines = "".join(
        "{}: {}\r\n".format(k, v) for k, v in headers.items()
    )
    request = request_line + header_lines + "\r\n"

    # 請求行和標頭用 UTF-8 轉成位元組，-H 的中文值也能送出，和 curl 的做法相同。
    # 請求行的路徑已在 url_parser 轉碼成 ASCII。內容已經是位元組，可以直接接上。
    if body is not None:
        request = request.encode("utf-8") + body
    else:
        request = request.encode("utf-8")

    return request


def build_basic_auth_header(username, password):
    # Basic Auth 是 HTTP 的一種認證方式。Base64 把認證字串轉成可放進標頭的 ASCII 字元。
    import base64
    credentials = "{}:{}".format(username, password)
    encoded = base64.b64encode(credentials.encode("utf-8")).decode("ascii")
    return ("Authorization", "Basic {}".format(encoded))


if __name__ == "__main__":
    from collections import namedtuple
    from url_parser import URLParts

    fake = URLParts("http", "example.com", 80, "/api/test", "q=1", None, None)

    req = build("GET", fake)
    print("GET request:")
    print(repr(req))
    print()

    req = build("POST", fake, body="name=alice&age=20")
    print("POST request:")
    print(repr(req))
    print()

    req = build("PUT", fake, body=b"\x00\x01\x02", content_type="application/octet-stream")
    print("PUT binary request:")
    print(repr(req))
    print()

    req = build("GET", fake, user_headers=[("Accept", "text/html")])
    print("GET with custom header:")
    print(repr(req))
