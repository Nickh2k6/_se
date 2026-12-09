import sys

VERBOSE = False


def set_verbose(enabled):
    global VERBOSE
    VERBOSE = enabled


def debug_print(msg):
    if VERBOSE:
        print(msg, file=sys.stderr)


def debug_http_head(prefix, raw_head):
    if not VERBOSE:
        return
    first_line, *headers = raw_head.decode("latin-1").split("\r\n")
    debug_print(f"{prefix} {first_line}")
    for header in headers:
        name, _, _ = header.partition(":")
        if name.lower() in {"authorization", "proxy-authorization", "cookie", "set-cookie"}:
            header = f"{name}: [redacted]"
        debug_print(f"{prefix} {header}")
    debug_print(prefix)


def escape_bytes(data):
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
