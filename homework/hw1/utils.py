import sys

VERBOSE = False


def set_verbose(enabled):
    global VERBOSE
    VERBOSE = enabled


def debug_print(msg):
    # -v 的追蹤資訊走標準錯誤輸出，避免和標準輸出的回應內容混在一起。
    if VERBOSE:
        print(msg, file=sys.stderr)


def debug_http_head(prefix, raw_head):
    if not VERBOSE:
        return
    # 送出的標頭用 UTF-8 編碼，先照 UTF-8 顯示。不是合法 UTF-8 時改用 Latin-1，任何位元組都能顯示。
    try:
        text = raw_head.decode("utf-8")
    except UnicodeDecodeError:
        text = raw_head.decode("latin-1")
    first_line, *headers = text.split("\r\n")
    debug_print(f"{prefix} {first_line}")
    for header in headers:
        name, _, _ = header.partition(":")
        # 保留敏感欄位的名稱，將除錯畫面中的值替換掉。
        if name.lower() in {"authorization", "proxy-authorization", "cookie", "set-cookie"}:
            header = f"{name}: [redacted]"
        debug_print(f"{prefix} {header}")
    debug_print(prefix)


def escape_bytes(data):
    # 把換行、定位字元和其他不可見位元組轉成可閱讀的跳脫表示。
    result = []
    for b in data:
        if b == 0x5c:
            result.append("\\\\")
        elif b == 0x0d:
            result.append("\\r")
        elif b == 0x0a:
            result.append("\\n")
        elif b == 0x09:
            result.append("\\t")
        elif 0x20 <= b <= 0x7e:
            result.append(chr(b))
        else:
            result.append("\\x{:02x}".format(b))
    return "".join(result)
