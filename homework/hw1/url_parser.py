# 將網址拆成連線需要的主機與連接埠，以及 HTTP 請求要使用的路徑與查詢參數。
from urllib.parse import quote, urlparse, urljoin
from collections import namedtuple

URLParts = namedtuple("URLParts", [
    "scheme", "host", "port", "path", "query", "username", "password"
])

DEFAULT_PORTS = {"http": 80, "https": 443}

# 網址中有特殊意義的符號，以及已經編碼過的 %，轉碼時保持原樣。
URL_SAFE_CHARS = "!$&'()*+,;=:@/?%[]~"


def percent_encode(text):
    # 中文、空白等不能直接放進請求行的字元，先轉成 UTF-8，再寫成 %E9%87%91 的形式。
    return quote(text, safe=URL_SAFE_CHARS)


def parse(url, base_url=None):
    # 有基準網址時，先補全相對路徑，再交給 urlparse() 拆解。
    if base_url:
        url = urljoin(base_url, url)

    parsed = urlparse(url)

    scheme = parsed.scheme.lower()
    if scheme not in ("http", "https"):
        raise ValueError("Unsupported scheme '{}', only http/https allowed".format(scheme))

    host = parsed.hostname
    if not host:
        raise ValueError("No hostname found in URL")

    # 網址明寫的連接埠優先，省略時依協定使用 80 或 443。
    if parsed.port is not None:
        port = parsed.port
    else:
        port = DEFAULT_PORTS[scheme]

    # 只有主機名時，請求的路徑是根目錄 /。# 後的頁內位置由客戶端使用。
    # 路徑和查詢參數會放進請求行，先轉碼成只含 ASCII 的格式。
    path = percent_encode(parsed.path) if parsed.path else "/"
    query = percent_encode(parsed.query)

    username = parsed.username
    password = parsed.password

    return URLParts(
        scheme=scheme,
        host=host,
        port=port,
        path=path,
        query=query,
        username=username,
        password=password,
    )


def format_host(url_parts):
    # IPv6 位址本身就有冒號，用方括號包住，才能和後面的連接埠區分。
    # 只有網址使用非預設連接埠時，才在主機後補上連接埠。
    host = url_parts.host
    if ":" in host:
        host = f"[{host}]"
    if url_parts.port != DEFAULT_PORTS[url_parts.scheme]:
        host = f"{host}:{url_parts.port}"
    return host


def build_url(url_parts):
    # 重組成除錯輸出用的網址。只包含協定、主機、連接埠、路徑和查詢參數。
    path = url_parts.path
    if url_parts.query:
        path = f"{path}?{url_parts.query}"
    return f"{url_parts.scheme}://{format_host(url_parts)}{path}"


if __name__ == "__main__":
    tests = [
        ("http://example.com", None,
         URLParts("http", "example.com", 80, "/", "", None, None)),
        ("https://example.com:8443/path", None,
         URLParts("https", "example.com", 8443, "/path", "", None, None)),
        ("http://user:pass@example.com/q?q=1#frag", None,
         URLParts("http", "example.com", 80, "/q", "q=1", "user", "pass")),
        ("http://example.com", None,
         URLParts("http", "example.com", 80, "/", "", None, None)),
        ("/new/path", "http://example.com:8080/old/path",
         URLParts("http", "example.com", 8080, "/new/path", "", None, None)),
        ("http://example.com/金門?q=金 門&a=%20", None,
         URLParts("http", "example.com", 80, "/%E9%87%91%E9%96%80",
                  "q=%E9%87%91%20%E9%96%80&a=%20", None, None)),
    ]

    all_pass = True
    for url, base, expected in tests:
        result = parse(url, base_url=base)
        if result != expected:
            print("FAIL: parse('{}', base='{}')".format(url, base))
            print("  expected: {}".format(expected))
            print("  got:      {}".format(result))
            all_pass = False
        else:
            print("OK:   parse('{}') -> {}".format(url, result))

    if all_pass:
        print("\nAll tests passed.")
    else:
        print("\nSome tests failed.")
