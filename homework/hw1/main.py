# 命令列入口。負責把參數交給網址解析、請求組裝、連線和回應解析等模組。
import argparse
import sys
from urllib.parse import urljoin

from url_parser import build_url, parse as parse_url
from http_request import build as build_request, build_basic_auth_header
from http_response import (
    IncompleteResponseError, ResponseError, get_redirect_url, is_redirect,
)
from socket_client import Connection, ConnectionError as ConnError, TimeoutError, DNSResolutionError
from utils import debug_http_head, debug_print, set_verbose

MAX_REDIRECTS = 20  # 限制轉址次數，避免兩個網址互相轉址時一直重送。
PROGRESS_WIDTH = 40


def parse_args():
    p = argparse.ArgumentParser(
        prog="mycurl",
        description="A curl-like HTTP client"
    )
    p.add_argument("urls", nargs="+", help="URL(s) to fetch")
    p.add_argument("-X", "--request",
                   help="HTTP method (defaults to POST with -d, otherwise GET)")
    p.add_argument("-H", "--header", action="append", default=[],
                   metavar="NAME:VALUE",
                   help="Custom header (repeatable)")
    p.add_argument("-d", "--data", default=None,
                   help="Request body (string or @filename)")
    p.add_argument("-o", "--output", default=None,
                   help="Write body to file")
    p.add_argument("-v", "--verbose", action="store_true",
                   help="Verbose output")
    p.add_argument("-L", "--location", action="store_true",
                   help="Follow redirects")
    p.add_argument("-m", "--max-time", type=float, default=None,
                   help="Timeout in seconds")
    p.add_argument("--user", default=None,
                   help="user:password for Basic auth")
    p.add_argument("--no-progress", action="store_true",
                   help="Disable progress bar")
    return p.parse_args()


def parse_headers(header_list):
    headers = []
    for h in header_list:
        if ":" not in h:
            print("Error: malformed header '{}' (use NAME:VALUE)".format(h),
                  file=sys.stderr)
            sys.exit(6)
        # 只用第一個冒號分隔名稱和值，因為值本身也可能有冒號。
        key, value = h.split(":", 1)
        headers.append((key.strip(), value.strip()))
    return headers


def read_body_data(data_arg):
    # None 代表沒指定內容，空字串則會編碼成長度為 0 的內容。
    if data_arg is None:
        return None
    if data_arg.startswith("@"):
        filepath = data_arg[1:]
        try:
            # 用二進位模式保留檔案原始位元組，圖片等檔案也能直接送出。
            with open(filepath, "rb") as f:
                return f.read()
        except IOError as e:
            print("Error: cannot read '{}': {}".format(filepath, e),
                  file=sys.stderr)
            sys.exit(6)
    return data_arg.encode("utf-8")


def show_progress(received, total):
    # 有回應總長度才算百分比。用 \r 把游標移回行首，讓進度更新在同一行。
    # 進度寫到標準錯誤輸出，標準輸出就能留給回應內容。
    if total is not None and total > 0:
        pct = min(received / total, 1.0)
        filled = int(PROGRESS_WIDTH * pct)
        bar = "=" * filled + "-" * (PROGRESS_WIDTH - filled)
        sys.stderr.write("\r[{}] {:.1f}% ({}/{})".format(
            bar, pct * 100, received, total))
    else:
        sys.stderr.write("\rReceived {} bytes".format(received))
    sys.stderr.flush()


def do_request(url_str, url_parts, method, headers, body, follow_redirects,
               timeout, auth_user, auth_pass, show_progress_bar, output_file):
    # 保留目前這一跳的網址、方法和內容，轉址時再依狀態碼更新。
    redirect_count = 0
    current_url = url_str
    current_method = method
    current_body = body
    progress_cb = show_progress if show_progress_bar else None

    while True:
        # 為這次請求複製標頭，讓下面加入的認證標頭只存在於這一份清單。
        req_headers = list(headers)

        if auth_user is not None:
            req_headers.append(build_basic_auth_header(auth_user, auth_pass))

        debug_print(f"* Target: {build_url(url_parts)}")
        request_bytes = build_request(
            current_method, url_parts,
            user_headers=req_headers,
            body=current_body
        )

        use_ssl = url_parts.scheme == "https"
        conn = Connection()
        try:
            conn.connect(url_parts.host, url_parts.port,
                        timeout=timeout, use_ssl=use_ssl)

            # HTTP 用兩次換行分隔標頭與內容。除錯時只印標頭和內容長度。
            head_end = request_bytes.index(b"\r\n\r\n")
            debug_http_head(">", request_bytes[:head_end])
            debug_print(f"* Request body: {len(request_bytes) - head_end - 4} bytes")
            conn.send(request_bytes)
            response = conn.receive(method=current_method, on_progress=progress_cb)

        # 將連線或解析例外轉成命令列結束碼，方便呼叫端分辨失敗原因。
        except DNSResolutionError as e:
            print("Error: {}".format(e), file=sys.stderr)
            return 6
        except TimeoutError as e:
            print("Error: {}".format(e), file=sys.stderr)
            return 28
        except ConnError as e:
            print("Error: {}".format(e), file=sys.stderr)
            return 7
        except IncompleteResponseError as e:
            print(f"Error: {e}", file=sys.stderr)
            return 18
        except ResponseError as e:
            print(f"Error: {e}", file=sys.stderr)
            return 56
        finally:
            # 成功、失敗或準備轉址都會先走到這裡，關閉這次使用的連線。
            conn.close()
            if show_progress_bar:
                sys.stderr.write("\n")
                sys.stderr.flush()

        if is_redirect(response) and follow_redirects:
            location = get_redirect_url(response)
            if not location:
                print("Error: {} redirect but no Location header".format(
                    response.status_code), file=sys.stderr)
                return 3

            redirect_count += 1
            if redirect_count > MAX_REDIRECTS:
                print("Error: too many redirects ({})".format(redirect_count),
                      file=sys.stderr)
                return 3
            try:
                # Location 可以只給相對路徑，例如 /go 收到 chunks 會轉到 /chunks。
                next_url = urljoin(current_url, location)
                next_parts = parse_url(next_url)
            except ValueError as e:
                print(f"Error: Invalid redirect URL: {e}", file=sys.stderr)
                return 3

            # 以協定、主機和連接埠辨識站點。任一項改變，就移除隨請求送出的認證資訊。
            origin = (url_parts.scheme, url_parts.host, url_parts.port)
            next_origin = (next_parts.scheme, next_parts.host, next_parts.port)
            if next_origin != origin:
                auth_user = None
                headers = [(name, value) for name, value in headers
                           if name.lower() not in {"authorization", "cookie"}]

            status = response.status_code
            previous_method = current_method
            # 301／302 的 POST 和 303 的非 HEAD 會改成 GET，連同內容相關標頭一起清除。
            # 307／308 保留這一跳使用的方法和內容。
            if ((status in (301, 302) and current_method == "POST")
                    or (status == 303 and current_method != "HEAD")):
                current_method = "GET"
                current_body = None
                headers = [(name, value) for name, value in headers
                           if name.lower() not in {"content-length", "content-type"}]
            debug_print(
                f"* Redirect {status}: {previous_method} -> {current_method} "
                f"{build_url(next_parts)}"
            )
            current_url, url_parts = next_url, next_parts
            continue

        # 完整讀完最後一個回應才輸出，並保留回應內容的原始位元組。
        try:
            if output_file:
                with open(output_file, "wb") as f:
                    f.write(response.body)
            else:
                sys.stdout.buffer.write(response.body)
        except OSError as e:
            print(f"Error: Could not write response: {e}", file=sys.stderr)
            return 23

        return 0


def main():
    args = parse_args()
    set_verbose(args.verbose)

    headers = parse_headers(args.header)
    body = read_body_data(args.data)
    # -X 優先，其次看有沒有用 -d 指定內容。即使 -d 是空字串，預設仍是 POST。
    method = args.request.upper() if args.request else ("POST" if body is not None else "GET")

    auth_user = None
    auth_pass = ""
    if args.user:
        if ":" in args.user:
            auth_user, auth_pass = args.user.split(":", 1)
        else:
            auth_user = args.user

    # 可以一次處理多個網址。某個網址失敗時，記下結束碼並繼續處理後面的網址。
    exit_code = 0
    for url in args.urls:
        try:
            url_parts = parse_url(url)
        except ValueError as e:
            print(f"Error: Invalid URL: {e}", file=sys.stderr)
            exit_code = 3
            continue

        # 認證資訊優先使用 --user，再使用各網址提供的資料。
        url_user, url_pass = auth_user, auth_pass
        if url_user is None and url_parts.username:
            url_user = url_parts.username
            url_pass = url_parts.password or ""

        code = do_request(
            url, url_parts, method, headers, body,
            follow_redirects=args.location,
            timeout=args.max_time,
            auth_user=url_user,
            auth_pass=url_pass,
            show_progress_bar=(not args.no_progress and args.output is not None),
            output_file=args.output
        )
        if code != 0:
            exit_code = code

    sys.exit(exit_code)


if __name__ == "__main__":
    main()
