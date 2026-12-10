# 第 10 章　demo_server.py：練習用伺服器

> 檔案：[demo_server.py](../demo_server.py)（74 行）
> 角色：在你自己的電腦上跑一台小伺服器，提供幾種**刻意設計**的回應，用來展示和測試 mycurl 的各項功能。

---

## 10.1 為什麼需要它

拿真實網站測試 mycurl 有幾個問題：

- 需要網路，而且網站可能改版或掛掉
- 無法控制它回什麼（想測 chunked，不一定剛好有網站用 chunked）
- 每次結果可能不同

自己架一台伺服器，回應內容**完全可預測**，想測什麼就設計什麼。

📌 這個檔案是**伺服器**，用的是 Python 內建的 `http.server` 模組，跟 mycurl 自己寫的 HTTP 程式碼完全無關。它是 mycurl 的「對手」，不是 mycurl 的一部分。

## 10.2 路由表

**路由（routing）** 是指「根據路徑決定要怎麼回應」：

| 路徑 | 回應 | 用來展示 |
|------|------|---------|
| `/go` | `302`，`Location: chunks`（相對網址） | `-L` 跟隨轉址、`urljoin` 處理相對網址 |
| `/chunks` | `200`，chunked 分兩段：`hello`、` world\n` | chunked 解析 |
| `/echo` | `200`，內容是 `method=<方法>\ndata=<收到的內容>\n` | 確認 `-X`、`-d` 有沒有正確送出 |
| `/large` | `200`，10000 個 `x` | 多次 `recv()`、進度條、`-o` 存檔 |
| `/empty` | `204`，沒有內容 | 沒有內容的回應要能正常結束 |
| 其他 | `404`，`Not found\n` | 一般錯誤頁 |

## 10.3 程式解說

### 處理請求的類別（第 7～8 行）

```python
class DemoHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
```

`BaseHTTPRequestHandler` 是 Python 內建的類別，已經會解析 HTTP 請求。我們**繼承**它，只要寫「收到請求後要回什麼」就好。

`protocol_version = "HTTP/1.1"`：回應的狀態行用 `HTTP/1.1`。預設是 `HTTP/1.0`。

### 共用的處理流程（第 10～29 行）

```python
def _handle_request(self):
    data = self.rfile.read(int(self.headers.get("Content-Length", "0")))
    path = urlsplit(self.path).path

    if path == "/go":
        self._send_fixed(302, location="chunks")
    elif path == "/chunks":
        self._send_chunks()
    elif path == "/echo":
        method = self.command.encode("ascii")
        self._send_fixed(200, b"method=" + method + b"\ndata=" + data + b"\n")
    elif path == "/large":
        self._send_fixed(200, b"x" * 10_000)
    elif path == "/empty":
        self._send_fixed(204)
    else:
        self._send_fixed(404, b"Not found\n")
```

`BaseHTTPRequestHandler` 已經幫我們準備好這些屬性：

| 屬性 | 內容 |
|------|------|
| `self.command` | 請求方法，例如 `"POST"` |
| `self.path` | 請求目標，例如 `"/echo?from=demo"` |
| `self.headers` | 請求標頭 |
| `self.rfile` | 讀取請求內容用的「檔案」 |
| `self.wfile` | 寫出回應用的「檔案」 |

- 第一行讀取請求內容：看 `Content-Length` 有多少就讀多少，沒有就讀 0 個。
- `urlsplit(self.path).path`：去掉 `?` 後面的查詢參數，只留路徑，所以 `/echo?from=demo` 也會被當成 `/echo`。
- `10_000`：Python 允許在數字中間加底線方便閱讀，就是 10000。
- `/echo` 把**收到的方法和內容原樣回傳**，用來驗證 mycurl 送出的東西對不對：

```text
$ python3 main.py -d 'name=金門' http://127.0.0.1:8000/echo
method=POST
data=name=金門

$ python3 main.py -X GET -d 'a=1' http://127.0.0.1:8000/echo
method=GET
data=a=1
```

### 送出固定長度的回應（第 31～40 行）

```python
def _send_fixed(self, status, body=b"", location=None):
    self.send_response(status)
    if status != 204:
        self.send_header("Content-Length", str(len(body)))
    if location is not None:
        self.send_header("Location", location)
    self.end_headers()
    if self.command != "HEAD":
        self.wfile.write(body)
```

- `send_response(status)`：寫出狀態行，並自動加上 `Server` 和 `Date` 兩個標頭。這就是為什麼 mycurl 的輸出裡會看到 `< Server: BaseHTTP/0.6 Python/3.10.12`。
- 204 不能有內容，所以也不送 `Content-Length`。
- HEAD 請求只送標頭，不送內容。**但 `Content-Length` 還是照實際長度送**，例如 `/large` 會送 `Content-Length: 10000`。這正好可以用來測試 mycurl 是否正確地「HEAD 不讀內容」（第 8 章 8.4.2）。

### 送出分段回應（第 42～51 行）

```python
def _send_chunks(self):
    self.send_response(200)
    self.send_header("Content-Type", "text/plain")
    self.send_header("Transfer-Encoding", "chunked")
    self.end_headers()
    if self.command != "HEAD":
        for chunk in (b"hello", b" world\n"):
            self.wfile.write(f"{len(chunk):X}\r\n".encode("ascii") + chunk + b"\r\n")
        self.wfile.write(b"0\r\n\r\n")
```

- `f"{len(chunk):X}"`：`:X` 代表「轉成大寫十六進位」。`len(b"hello")` = 5 → `"5"`；如果長度是 26，就會寫成 `"1A"`。
- 每一段寫一次：`長度\r\n內容\r\n`
- 最後寫 `0\r\n\r\n` 代表結束。

因為每一段是分開呼叫 `write`，資料可能分成好幾批抵達 mycurl，正好可以觀察緩衝區的運作（第 3 章第 12 站）。

### 方法分派（第 53～56 行）

```python
do_GET = _handle_request
do_POST = _handle_request
do_HEAD = _handle_request
```

`BaseHTTPRequestHandler` 的規則是：收到 GET 請求就呼叫 `do_GET`、收到 POST 就呼叫 `do_POST`，以此類推。這三行讓三種方法都使用同一個處理函式。

📌 沒有定義 `do_PUT`、`do_DELETE`，所以 `-X PUT` 會收到伺服器內建的 `501 Unsupported method` 錯誤頁。

### 啟動伺服器（第 60～74 行）

```python
def main():
    parser = argparse.ArgumentParser(description="Local HTTP/1.1 demo for mycurl")
    parser.add_argument("--port", type=int, default=8000)
    args = parser.parse_args()
    with ThreadingHTTPServer(("127.0.0.1", args.port), DemoHandler) as server:
        print(f"Demo server: http://127.0.0.1:{server.server_port}", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
```

- `--port`：預設 8000，可以改，例如 `python3 demo_server.py --port 9000`。
- `ThreadingHTTPServer`：能**同時**處理多個連線的伺服器。每個連線分配一個執行緒（thread）處理。
- `("127.0.0.1", 8000)`：只綁定在本機位址，所以**只有你自己的電腦連得到**，別人無法從網路連進來，比較安全。
- `serve_forever()`：永遠等待連線，所以這個終端機會被佔住。
- `except KeyboardInterrupt`：按 `Ctrl+C` 時 Python 會丟出 `KeyboardInterrupt`，這裡把它接住，讓伺服器安靜地結束，不印出一大串錯誤訊息。

## 10.4 本章小結

- demo_server 用 Python 內建的 `http.server` 架設，不是 mycurl 的一部分。
- 六種路徑各自對應 mycurl 的一項功能。
- 只綁定 `127.0.0.1`，只有本機能連。
- `/echo` 是驗證「mycurl 到底送出了什麼」的好工具。

下一章：[第 11 章　測試](11-tests.md)
