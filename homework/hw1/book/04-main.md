# 第 4 章　main.py：總指揮

> 檔案：[main.py](../main.py)（257 行）
> 角色：讀懂使用者的指令，依序呼叫其他模組，處理轉址，最後輸出結果並回報結束碼。

`main.py` 本身不懂網址格式、不會組 HTTP、也不碰 socket，這些都交給其他模組。它只負責**流程控制**。

---

## 4.1 開頭：import 與常數（第 1～15 行）

```python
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

MAX_REDIRECTS = 20
PROGRESS_WIDTH = 40
```

- `parse as parse_url`：`url_parser` 裡的函式叫 `parse`，這個名字太常見，所以在 main.py 裡改叫 `parse_url`，一看就知道在拆網址。`build as build_request` 也是同樣的道理。
- `ConnectionError as ConnError`：📌 Python 本身就有一個內建的 `ConnectionError`。`socket_client.py` 又自己定義了一個同名的類別。改名成 `ConnError`，可以避免讀程式的人把兩者搞混。`TimeoutError` 也是 socket_client 自己定義的那一個，不是 Python 內建的。
- `MAX_REDIRECTS = 20`：最多跟隨 20 次轉址。如果 A 轉到 B、B 又轉回 A，沒有上限的話會永遠繞圈。
- `PROGRESS_WIDTH = 40`：進度條的寬度是 40 個字元。

## 4.2 `parse_args()`：定義並讀取參數（第 18～43 行）

```python
p = argparse.ArgumentParser(prog="mycurl", description="A curl-like HTTP client")
p.add_argument("urls", nargs="+", help="URL(s) to fetch")
p.add_argument("-X", "--request", help=...)
p.add_argument("-H", "--header", action="append", default=[], metavar="NAME:VALUE", help=...)
...
return p.parse_args()
```

`argparse` 是 Python 內建的「命令列參數解析器」。你只要宣告有哪些參數，它就會自動：

- 讀取 `sys.argv`，把參數放進對應的欄位
- 產生 `-h` 說明頁
- 參數錯誤時印出用法並結束程式

每一個 `add_argument` 的意思：

| 宣告 | 意思 | 存到哪裡 |
|------|------|---------|
| `"urls", nargs="+"` | 沒有 `-` 開頭的叫「位置參數」，`+` 代表**至少一個**，可以很多個 | `args.urls`（清單） |
| `"-X", "--request"` | 短名和長名都可以用：`-X POST` 或 `--request POST` | `args.request` |
| `"-H", ..., action="append", default=[]` | 每出現一次就**加進清單**，所以可以重複寫多個 `-H` | `args.header`（清單） |
| `"-d", "--data", default=None` | 沒給就是 `None` | `args.data` |
| `"-o", "--output"` | 輸出檔名 | `args.output` |
| `"-v", ..., action="store_true"` | 「開關」型參數，不用帶值，有出現就是 `True` | `args.verbose` |
| `"-L", ..., action="store_true"` | 開關 | `args.location` |
| `"-m", ..., type=float` | 自動把字串 `"5"` 轉成數字 `5.0` | `args.max_time` |
| `"--user"` | 只有長名 | `args.user` |
| `"--no-progress", action="store_true"` | 長名中的 `-` 會變成 `_` | `args.no_progress` |

📌 長名決定欄位名稱：`--request` → `args.request`，`--max-time` → `args.max_time`。

實際的說明頁（`python3 main.py -h`）：

```text
usage: mycurl [-h] [-X REQUEST] [-H NAME:VALUE] [-d DATA] [-o OUTPUT] [-v]
              [-L] [-m MAX_TIME] [--user USER] [--no-progress]
              urls [urls ...]
```

如果完全不給網址，`argparse` 會自己報錯並以結束碼 2 離開，`main()` 根本不會執行。

## 4.3 `parse_headers()`：整理 `-H`（第 46～56 行）

```python
def parse_headers(header_list):
    headers = []
    for h in header_list:
        if ":" not in h:
            print("Error: malformed header '{}' (use NAME:VALUE)".format(h), file=sys.stderr)
            sys.exit(6)
        key, value = h.split(":", 1)
        headers.append((key.strip(), value.strip()))
    return headers
```

輸入：`["Accept: text/html", "X-Token: a:b:c"]`
輸出：`[("Accept", "text/html"), ("X-Token", "a:b:c")]`

- `h.split(":", 1)`：**只切第一個冒號**。第二個參數 `1` 代表「最多切一次」，所以 `"X-Token: a:b:c"` 會切成 `"X-Token"` 和 `" a:b:c"`，值裡面的冒號會保留。
- `.strip()`：去掉前後的空白。
- 沒有冒號就是格式錯誤，印錯誤訊息到 stderr，以結束碼 6 離開。
- 為什麼用「清單裝 tuple」而不用 dict？因為清單能保留順序，也能存放同名的標頭。

## 4.4 `read_body_data()`：讀取 `-d` 的內容（第 59～73 行）

```python
def read_body_data(data_arg):
    if data_arg is None:
        return None
    if data_arg.startswith("@"):
        filepath = data_arg[1:]
        try:
            with open(filepath, "rb") as f:
                return f.read()
        except IOError as e:
            print(...); sys.exit(6)
    return data_arg.encode("utf-8")
```

三種情況：

| 輸入 | 回傳 | 說明 |
|------|------|------|
| 沒有 `-d` | `None` | 代表「沒有內容」 |
| `-d @photo.jpg` | 檔案的原始位元組 | `data_arg[1:]` 去掉開頭的 `@` 得到檔名，用 `"rb"`（二進位）模式讀，圖片也能正確傳送 |
| `-d 'name=金門'` | `b'name=\xe9\x87\x91\xe9\x96\x80'` | 用 UTF-8 編碼成 11 個位元組 |

📌 `None` 和空字串不一樣：`-d ''` 會回傳 `b""`（長度 0 的內容），請求方法仍然會預設成 POST，並送出 `Content-Length: 0`。`None` 則是完全沒有內容，也不會送 `Content-Length`。

## 4.5 `show_progress()`：進度條（第 76～87 行）

```python
def show_progress(received, total):
    if total is not None and total > 0:
        pct = min(received / total, 1.0)
        filled = int(PROGRESS_WIDTH * pct)
        bar = "=" * filled + "-" * (PROGRESS_WIDTH - filled)
        sys.stderr.write("\r[{}] {:.1f}% ({}/{})".format(bar, pct * 100, received, total))
    else:
        sys.stderr.write("\rReceived {} bytes".format(received))
    sys.stderr.flush()
```

這是一個 **callback**：`main.py` 不會自己呼叫它，而是把它交給解析器。解析器每收到一段內容，就呼叫 `show_progress(目前收到幾個位元組, 總共幾個)`。

- **知道總長度**（有 `Content-Length`）：畫進度條。例如收到 8076/10000 時，`pct = 0.8076`，`filled = int(40 × 0.8076) = 32`，畫出 32 個 `=` 和 8 個 `-`。
- **不知道總長度**（chunked 或讀到連線關閉）：只顯示「已收到幾個位元組」。
- `\r`：游標回到**這一行的開頭**，但不換行。下一次寫入就會蓋掉上一次的內容，所以進度條看起來是在原地更新。
- `{:.1f}`：顯示到小數點後一位。
- `flush()`：立刻輸出。stderr 有時會先暫存起來再一起輸出，不 flush 的話可能看不到即時更新。
- `min(..., 1.0)`：保險，避免顯示超過 100%。

實際執行 `-o` 的畫面（同一行被更新兩次）：

```text
[================================--------] 80.8% (8076/10000)
[========================================] 100.0% (10000/10000)
```

為什麼第一次是 8076？因為第一次 `recv()` 拿到 8192 個位元組，其中 116 個是標頭，剩下 8192 − 116 = 8076 個才是內容。

## 4.6 `do_request()`：一次完整的 HTTP 交換（第 90～205 行）

這是 main.py 最長的函式。參數很多，因為它需要知道所有設定：

```python
def do_request(url_str, url_parts, method, headers, body, follow_redirects,
               timeout, auth_user, auth_pass, show_progress_bar, output_file):
```

### 4.6.1 初始化（第 93～97 行）

```python
redirect_count = 0
current_url = url_str
current_method = method
current_body = body
progress_cb = show_progress if show_progress_bar else None
```

`current_` 開頭的變數代表「**這一跳**」的狀態。轉址時方法和內容可能改變（例如 POST 變成 GET），所以要另外存一份，不直接改原本的參數。

`progress_cb`：需要進度條就放 `show_progress` 函式本身，不需要就放 `None`。

### 4.6.2 主迴圈：組請求（第 99～111 行）

```python
while True:
    req_headers = list(headers)
    if auth_user is not None:
        req_headers.append(build_basic_auth_header(auth_user, auth_pass))
    debug_print(f"* Target: {build_url(url_parts)}")
    request_bytes = build_request(current_method, url_parts,
                                  user_headers=req_headers, body=current_body)
```

- `list(headers)`：**複製**一份標頭清單。如果直接在 `headers` 上 `append` 認證標頭，每轉址一次就會多加一個。複製之後，每一圈都從乾淨的清單開始。
- 有帳號就加上 `Authorization` 標頭（第 6 章說明怎麼產生）。

### 4.6.3 連線、送出、接收（第 113～124 行）

```python
use_ssl = url_parts.scheme == "https"
conn = Connection()
try:
    conn.connect(url_parts.host, url_parts.port, timeout=timeout, use_ssl=use_ssl)
    head_end = request_bytes.index(b"\r\n\r\n")
    debug_http_head(">", request_bytes[:head_end])
    debug_print(f"* Request body: {len(request_bytes) - head_end - 4} bytes")
    conn.send(request_bytes)
    response = conn.receive(method=current_method, on_progress=progress_cb)
```

- `request_bytes.index(b"\r\n\r\n")`：找到標頭結束的位置，`request_bytes[:head_end]` 就是標頭部分，交給 `debug_http_head` 印出來。
- 內容長度 = 總長度 − 標頭長度 − 4（`\r\n\r\n` 佔 4 個位元組）。
- `receive` 要知道 `method`，因為 HEAD 請求的回應沒有內容（第 8 章）。

### 4.6.4 錯誤轉成結束碼（第 127～147 行）

```python
except DNSResolutionError as e:      → return 6
except TimeoutError as e:            → return 28
except ConnError as e:               → return 7
except IncompleteResponseError as e: → return 18
except ResponseError as e:           → return 56
finally:
    conn.close()
    if show_progress_bar:
        sys.stderr.write("\n"); sys.stderr.flush()
```

📌 **順序的道理**：`DNSResolutionError` 和 `TimeoutError` 都是 `ConnError` 的子類別，所以要排在 `ConnError` **前面**；`IncompleteResponseError` 是 `ResponseError` 的子類別，所以排在它前面。順序反過來的話，DNS 錯誤會被 `except ConnError` 先抓走，變成結束碼 7 而不是 6。

類別關係：

```
ConnError（socket_client 的 ConnectionError）
 ├─ DNSResolutionError        → 6
 ├─ ConnectionRefusedError    → 7（被 ConnError 那一行抓到）
 └─ TimeoutError              → 28

ValueError
 └─ ResponseError             → 56
     └─ IncompleteResponseError → 18
```

`finally` 一定會執行，就算 `except` 裡已經 `return` 了也一樣，所以連線**保證會被關閉**。進度條最後補一個換行，免得下一行文字接在進度條後面。

### 4.6.5 轉址處理（第 149～192 行）

```python
if is_redirect(response) and follow_redirects:
```

**兩個條件都要成立**：狀態碼是 301/302/303/307/308，**而且**使用者有加 `-L`。

**步驟 1：取得 Location**

```python
location = get_redirect_url(response)
if not location:
    print("Error: ... redirect but no Location header"); return 3
```

說要轉址卻沒說轉去哪裡，是伺服器的錯，以結束碼 3 結束。

**步驟 2：計算次數**

```python
redirect_count += 1
if redirect_count > MAX_REDIRECTS: ... return 3
```

**步驟 3：算出下一個網址**

```python
next_url = urljoin(current_url, location)
next_parts = parse_url(next_url)
```

`urljoin` 處理相對網址的規則跟資料夾路徑很像：

| 目前網址 | Location | 結果 |
|----------|----------|------|
| `http://h/go` | `chunks` | `http://h/chunks` |
| `http://h/a/b` | `c` | `http://h/a/c`（與 `b` 同一層） |
| `http://h/a/b` | `/c` | `http://h/c`（`/` 開頭代表從根目錄算起） |
| `http://h/a/b` | `http://other/x` | `http://other/x`（完整網址直接採用） |

`parse_url` 如果發現網址不合法（例如轉到 `ftp://`），會丟出 `ValueError`，以結束碼 3 結束。

**步驟 4：換站時移除敏感資料**（第 170～175 行）

```python
origin = (url_parts.scheme, url_parts.host, url_parts.port)
next_origin = (next_parts.scheme, next_parts.host, next_parts.port)
if next_origin != origin:
    auth_user = None
    headers = [(name, value) for name, value in headers
               if name.lower() not in {"authorization", "cookie"}]
```

**origin（來源）** = 協定 + 主機 + 連接埠，三者都相同才算同一個網站。

📌 這是**安全措施**：你把密碼交給 A 網站，A 卻叫你轉去 B 網站。如果密碼也一起帶過去，B 就拿到你的密碼了。所以只要換了站，就清掉 `--user` 的帳號，以及 `-H` 裡的 `Authorization` 和 `Cookie` 標頭。

這裡用的是**串列推導式（list comprehension）**：`[x for x in 清單 if 條件]`，意思是「只保留符合條件的項目」。

**步驟 5：決定下一跳的方法**（第 177～186 行）

```python
if ((status in (301, 302) and current_method == "POST")
        or (status == 303 and current_method != "HEAD")):
    current_method = "GET"
    current_body = None
    headers = [... 去掉 content-length 和 content-type ...]
```

| 狀態碼 | 原本是 POST | 原本是 GET | 原本是 HEAD |
|--------|-------------|------------|-------------|
| 301、302 | **改成 GET**，清掉內容 | 維持 GET | 維持 HEAD |
| 303 | **改成 GET**，清掉內容 | 維持 GET | 維持 HEAD |
| 307、308 | 維持 POST，**內容照送** | 維持 GET | 維持 HEAD |

為什麼這樣設計？這是 HTTP 規格和瀏覽器的慣例：

- **303** 的意思就是「請用 GET 去拿結果」，例如表單送出後，跳轉到「感謝頁面」。
- **301/302** 在規格上本來不該改方法，但早期瀏覽器都把 POST 改成 GET，大家只好沿用。
- **307/308** 是後來新增的狀態碼，明確規定「**不准**改方法」。

內容清掉之後，描述內容的 `Content-Length` 和 `Content-Type` 標頭也要一起拿掉，否則伺服器會以為還有內容要收。

**步驟 6：前往下一跳**

```python
debug_print(f"* Redirect {status}: {previous_method} -> {current_method} {build_url(next_parts)}")
current_url, url_parts = next_url, next_parts
continue
```

`continue` 跳回 `while True` 的開頭，用新的網址再跑一次。

### 4.6.6 輸出結果（第 195～205 行）

```python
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
```

- `"wb"`：寫入（write）+ 二進位。檔案已存在會被**覆蓋**。
- `sys.stdout.buffer`：標準輸出的位元組介面。直接用 `print()` 的話必須先把位元組解碼成字串，遇到圖片之類的二進位資料就會出錯。
- 寫入失敗（例如沒有權限、資料夾不存在）→ 結束碼 23。

📌 **只有「最後一跳」的內容會被輸出**，轉址過程中的 302 回應內容不會印出來。而且要等**整份回應完整讀完**才輸出：如果讀到一半斷線（結束碼 18），前面已經收到的部分也不會印出，避免輸出殘缺的資料。

## 4.7 `main()`：程式進入點（第 208～253 行）

```python
def main():
    args = parse_args()
    set_verbose(args.verbose)
    headers = parse_headers(args.header)
    body = read_body_data(args.data)
    method = args.request.upper() if args.request else ("POST" if body is not None else "GET")
```

**方法決定規則**（第 215 行）可以展開成：

```python
if args.request:               # 有 -X
    method = args.request.upper()     # -X post 也會變成 POST
elif body is not None:         # 沒有 -X 但有 -d
    method = "POST"
else:
    method = "GET"
```

這行用的是 Python 的**三元運算式**：`A if 條件 else B`。

**處理 `--user`**（第 217～223 行）：

```python
auth_user = None
auth_pass = ""
if args.user:
    if ":" in args.user:
        auth_user, auth_pass = args.user.split(":", 1)   # "alice:secret" → "alice", "secret"
    else:
        auth_user = args.user                             # "alice" → 密碼是空字串
```

**對每個網址執行**（第 226～253 行）：

```python
exit_code = 0
for url in args.urls:
    try:
        url_parts = parse_url(url)
    except ValueError as e:
        print(...); exit_code = 3; continue

    url_user, url_pass = auth_user, auth_pass
    if url_user is None and url_parts.username:
        url_user = url_parts.username
        url_pass = url_parts.password or ""

    code = do_request(...)
    if code != 0:
        exit_code = code

sys.exit(exit_code)
```

- 可以一次給多個網址：`python3 main.py URL1 URL2`。某一個失敗了也會**繼續處理下一個**，最後的結束碼是「最後一個失敗的網址」的錯誤碼，全部成功才是 0。
- **帳號優先順序**：`--user` 優先；沒給 `--user` 時，才使用網址裡的 `http://帳號:密碼@主機/`。
- `url_parts.password or ""`：網址只寫帳號沒寫密碼時，`password` 是 `None`，改成空字串。
- `sys.exit(exit_code)`：結束程式並交出結束碼。

## 4.8 本章小結

| 函式 | 一句話 |
|------|--------|
| `parse_args` | 用 argparse 把 `sys.argv` 變成 `args` |
| `parse_headers` | `"A: b"` → `("A", "b")` |
| `read_body_data` | `-d` 的字串或檔案 → 位元組 |
| `show_progress` | 進度條 callback，用 `\r` 原地更新 |
| `do_request` | 組請求 → 連線 → 送 → 收 → 關閉；轉址就再跑一圈；最後輸出 |
| `main` | 準備好所有資料，對每個網址呼叫 `do_request`，回報結束碼 |

### 自我檢查

1. `python3 main.py -X put -d x http://h/` 用的是什麼方法？
2. 為什麼 `except DNSResolutionError` 要寫在 `except ConnError` 前面？
3. POST 遇到 307 轉址，下一跳會送出內容嗎？遇到 302 呢？

<details><summary>答案</summary>

1. `PUT`（`-X` 優先，而且會轉成大寫）。
2. `DNSResolutionError` 是 `ConnError` 的子類別。如果 `ConnError` 寫在前面，DNS 錯誤會先被它抓走，結束碼就會變成 7 而不是 6。
3. 307 會，方法維持 POST，內容照送；302 不會，方法改成 GET，內容清掉。

</details>

下一章：[第 5 章　url_parser.py](05-url-parser.md)
