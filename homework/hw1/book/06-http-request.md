# 第 6 章　http_request.py：組請求

> 檔案：[http_request.py](../http_request.py)（84 行）
> 角色：依照 HTTP/1.1 的格式，把方法、網址、標頭、內容組成一串**可以直接送上網路的位元組**。

---

## 6.1 目標長相

這個模組要產生的東西，就是第 1 章看過的請求格式：

```
POST /echo?from=demo HTTP/1.1\r\n
Host: 127.0.0.1:8000\r\n
User-Agent: mycurl/1.0\r\n
Connection: close\r\n
Content-Length: 11\r\n
Content-Type: application/x-www-form-urlencoded\r\n
\r\n
name=金門（UTF-8 的 11 個位元組）
```

## 6.2 `build()` 逐段解說（第 7～50 行）

```python
DEFAULT_USER_AGENT = "mycurl/1.0"

def build(method, url_parts, user_headers=None, body=None, content_type=None):
    headers = {}
```

用 dict 存放標頭。📌 從 Python 3.7 開始，dict 會**記住放入的順序**，所以標頭送出的順序就是放進去的順序。

### 步驟 1：請求目標

```python
path = url_parts.path
if url_parts.query:
    path = "{}?{}".format(path, url_parts.query)
```

路徑和查詢參數組回來，例如 `/echo` + `from=demo` → `/echo?from=demo`。

### 步驟 2：固定的三個標頭

```python
headers["Host"] = format_host(url_parts)
headers["User-Agent"] = DEFAULT_USER_AGENT
headers["Connection"] = "close"
```

| 標頭 | 為什麼需要 |
|------|-----------|
| `Host` | HTTP/1.1 **規定必須有**。一台伺服器可能同時架了好幾個網站（同一個 IP），伺服器要靠 `Host` 分辨你要找哪一個。 |
| `User-Agent` | 自我介紹：「我是 mycurl 1.0 版」。伺服器可以用它做統計，或針對不同客戶端調整回應。 |
| `Connection: close` | 請伺服器「回完這一次就關閉連線」。HTTP/1.1 預設會讓連線保持開著，方便送下一個請求。但 mycurl 每次只送一個請求，請伺服器主動關閉，流程比較單純，也讓「讀到連線關閉為止」這種回應能正常結束。 |

### 步驟 3：有內容時加上內容相關標頭

```python
if body is not None:
    if isinstance(body, str):
        body = body.encode("utf-8")
    headers["Content-Length"] = str(len(body))
    if content_type is None and method.upper() != "GET":
        content_type = "application/x-www-form-urlencoded"
    if content_type:
        headers["Content-Type"] = content_type
```

- `isinstance(body, str)`：檢查 body 是不是字串。是的話先轉成 UTF-8 位元組。從 main.py 傳進來的已經是位元組了，這一行是讓其他人直接呼叫 `build()` 時也能傳字串。
- `Content-Length`：**位元組數**。`len()` 作用在 bytes 上，算的就是位元組數。
- `Content-Type`：告訴伺服器內容是什麼格式。預設用 `application/x-www-form-urlencoded`，也就是網頁表單送出時的格式（`key=value&key2=value2`），跟真正的 `curl -d` 一樣。
- 📌 **GET 不加 Content-Type**：`-X GET -d a=1` 雖然有內容，但 GET 帶內容本來就不常見，所以只送 `Content-Length`，不替它猜格式。實際輸出可以驗證這一點：

```text
> GET /echo HTTP/1.1
> Host: 127.0.0.1:8000
> User-Agent: mycurl/1.0
> Connection: close
> Content-Length: 3
>
```

### 步驟 4：使用者的標頭最後放

```python
if user_headers:
    for key, value in user_headers:
        headers[key] = value
```

`-H` 的標頭最後才放進 dict。如果名稱跟前面的預設標頭**完全一樣**，就會覆蓋掉預設值。例如 `-H 'User-Agent: hello'` 會把 `mycurl/1.0` 換成 `hello`。

📌 「完全一樣」包含大小寫。dict 的 key 會區分大小寫，所以 `-H 'user-agent: hello'` 不會覆蓋，而是**多出一個**標頭，送出去會同時有 `User-Agent` 和 `user-agent`。HTTP 規定標頭名稱不分大小寫，所以這種寫法對伺服器來說等於送了兩個重複的標頭，使用時要注意。

### 步驟 5：組合並轉成位元組

```python
request_line = "{} {} HTTP/1.1\r\n".format(method.upper(), path)
header_lines = "".join(
    "{}: {}\r\n".format(k, v) for k, v in headers.items()
)
request = request_line + header_lines + "\r\n"
```

- `request_line`：例如 `POST /echo?from=demo HTTP/1.1\r\n`
- `header_lines`：每個標頭組成 `名稱: 值\r\n`，再用 `"".join(...)` 全部串起來。括號裡 `... for k, v in headers.items()` 是**產生器運算式**，作用就像一個小迴圈。
- 最後多加一個 `\r\n`，形成標頭結束的空行。

```python
if body is not None:
    request = request.encode("utf-8") + body
else:
    request = request.encode("utf-8")
return request
```

📌 **請求行、標頭和內容是分開處理的：**

- 請求行和標頭用 **UTF-8** 編碼。
  - 請求行裡的路徑在 `url_parser` 就已經轉碼成純 ASCII（第 5 章 5.3 節），所以這裡編碼後不會變。
  - 標頭如果有中文，例如 `-H 'X-Name: 金門'`，會以 UTF-8 位元組送出，跟真正的 curl 做法相同。HTTP 規格建議標頭只用 ASCII，伺服器不一定看得懂非 ASCII 的標頭，但至少 mycurl 不會當掉，送出的內容也跟使用者輸入的一致。
- 內容（body）**已經是位元組**，直接接在後面，不再做任何轉換。這樣不管內容是 UTF-8 文字、圖片還是任何二進位資料，都會原封不動送出。

> **修正紀錄**：早期版本這裡用的是 Latin-1。Latin-1 沒有中文字，所以 `-H 'X-Name: 金門'` 或網址含中文時，`encode("latin-1")` 會丟出 `UnicodeEncodeError`，程式直接當掉，結束碼 1。現在改成：網址在 `url_parser` 先轉碼，標頭改用 UTF-8 編碼。實際效果：
>
> ```text
> $ python3 main.py -v -H 'X-Name: 金門' http://127.0.0.1:8000/echo
> > GET /echo HTTP/1.1
> ...
> > X-Name: 金門
> ```

字串 `+` 字串、位元組 `+` 位元組都可以，但字串和位元組不能直接相加，所以要先 `encode` 再接上 body。

## 6.3 實際輸出

直接執行模組會跑它的自我示範：

```bash
python3 http_request.py
```

```text
GET request:
b'GET /api/test?q=1 HTTP/1.1\r\nHost: example.com\r\nUser-Agent: mycurl/1.0\r\nConnection: close\r\n\r\n'

POST request:
b'POST /api/test?q=1 HTTP/1.1\r\nHost: example.com\r\nUser-Agent: mycurl/1.0\r\nConnection: close\r\nContent-Length: 17\r\nContent-Type: application/x-www-form-urlencoded\r\n\r\nname=alice&age=20'

PUT binary request:
b'PUT /api/test?q=1 HTTP/1.1\r\nHost: example.com\r\nUser-Agent: mycurl/1.0\r\nConnection: close\r\nContent-Length: 3\r\nContent-Type: application/octet-stream\r\n\r\n\x00\x01\x02'

GET with custom header:
b'GET /api/test?q=1 HTTP/1.1\r\nHost: example.com\r\nUser-Agent: mycurl/1.0\r\nConnection: close\r\nAccept: text/html\r\n\r\n'
```

`repr()` 會把看不見的字元用跳脫符號顯示，所以 `\r\n` 看得清清楚楚。第三個例子的 `\x00\x01\x02` 是三個二進位位元組，證明內容會被原封不動接在後面。

## 6.4 `build_basic_auth_header()`：帳號密碼標頭（第 53～58 行）

```python
def build_basic_auth_header(username, password):
    import base64
    credentials = "{}:{}".format(username, password)
    encoded = base64.b64encode(credentials.encode("utf-8")).decode("ascii")
    return ("Authorization", "Basic {}".format(encoded))
```

**Basic Auth（基本認證）** 是 HTTP 最簡單的登入方式：把 `帳號:密碼` 經過 Base64 轉換後，放進 `Authorization` 標頭。

```
"alice:secret"
  → UTF-8 位元組
  → Base64 → "YWxpY2U6c2VjcmV0"
  → ("Authorization", "Basic YWxpY2U6c2VjcmV0")
```

**Base64 是什麼？** 一種把任意位元組轉成只有 `A-Z a-z 0-9 + / =` 這 64 種字元的方法。標頭只能放安全的文字字元，所以要先轉換。

📌 **Base64 不是加密**，任何人都可以輕易轉回原文。所以 Basic Auth 一定要搭配 HTTPS 才安全。這也是為什麼 `-v` 會把這個標頭顯示成 `Authorization: [redacted]`（第 9 章），還有轉址到別的網站時要把它拿掉（第 4 章）。

`import base64` 寫在函式裡面，代表只有真的用到這個函式時才會載入 base64 模組。寫在檔案開頭也可以，效果一樣。

回傳值是一個 `(名稱, 值)` 的 tuple，跟 `parse_headers` 產生的格式一樣，所以 main.py 可以直接 `append` 到標頭清單裡。

## 6.5 本章小結

- `build()`：請求行 + `Host`/`User-Agent`/`Connection` + 內容相關標頭 + `-H` 標頭 + 空行 + 內容。
- 請求行和標頭用 UTF-8 編碼（路徑已先轉成 ASCII）；內容維持原本的位元組。
- `Content-Length` 是位元組數；GET 不自動加 `Content-Type`。
- `-H` 名稱完全相同（含大小寫）才會覆蓋預設標頭。
- Basic Auth 只是 Base64 轉換，不是加密。

### 自我檢查

1. `build("GET", parts)` 送出的位元組最後四個是什麼？
2. 為什麼不把整個請求（包括內容）一起編碼？

<details><summary>答案</summary>

1. `\r\n\r\n`：最後一個標頭的行尾，加上代表標頭結束的空行。
2. 內容在 main.py 已經轉成位元組了（可能是 UTF-8 文字，也可能是圖片），本來就不是字串，不需要也不應該再編碼一次。

</details>

下一章：[第 7 章　socket_client.py](07-socket-client.md)
