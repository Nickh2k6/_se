# 第 3 章　一行指令的旅程

> 這是全書最重要的一章。我們拿一行真實的指令，從你按下 Enter 開始，追蹤到螢幕上出現 `hello world` 為止。每一步都會標出是哪個檔案的哪一行在工作。

---

## 3.0 要追蹤的指令

先在第一個終端機啟動示範伺服器：

```bash
python3 demo_server.py
```

再在第二個終端機執行：

```bash
python3 main.py -v -L http://127.0.0.1:8000/go
```

這行指令的意思是：

- `-v`：verbose，把過程印出來給我看
- `-L`：location，遇到轉址就自動跟過去
- `http://127.0.0.1:8000/go`：要抓的網址

實際印出的完整結果如下（我在每一行左邊加了編號，方便後面對照）：

```text
 1  * Target: http://127.0.0.1:8000/go
 2  * Resolved 127.0.0.1: 127.0.0.1
 3  * Connecting to 127.0.0.1:8000
 4  * Connected to 127.0.0.1:8000
 5  > GET /go HTTP/1.1
 6  > Host: 127.0.0.1:8000
 7  > User-Agent: mycurl/1.0
 8  > Connection: close
 9  >
10  * Request body: 0 bytes
11  * Sent 85 bytes
12  * recv(): 133 bytes
13  < HTTP/1.1 302 Found
14  < Server: BaseHTTP/0.6 Python/3.10.12
15  < Date: Thu, 10 Dec 2026 08:02:14 GMT
16  < Content-Length: 0
17  < Location: chunks
18  <
19  * Body framing: Content-Length: 0
20  * Response body: 0 bytes
21  * Redirect 302: GET -> GET http://127.0.0.1:8000/chunks
22  * Target: http://127.0.0.1:8000/chunks
23  * Resolved 127.0.0.1: 127.0.0.1
24  * Connecting to 127.0.0.1:8000
25  * Connected to 127.0.0.1:8000
26  > GET /chunks HTTP/1.1
27  > Host: 127.0.0.1:8000
28  > User-Agent: mycurl/1.0
29  > Connection: close
30  >
31  * Request body: 0 bytes
32  * Sent 89 bytes
33  * recv(): 157 bytes
34  < HTTP/1.1 200 OK
35  < Server: BaseHTTP/0.6 Python/3.10.12
36  < Date: Thu, 10 Dec 2026 08:02:14 GMT
37  < Content-Type: text/plain
38  < Transfer-Encoding: chunked
39  <
40  * Body framing: Transfer-Encoding: chunked
41  * Chunk size: 5 bytes
42  * recv(): 17 bytes
43  * Chunk size: 7 bytes
44  * Chunk size: 0 bytes
45  * Response body: 12 bytes
46  hello world
```

符號的意思：

- `*`：程式自己做的事或判斷
- `>`：送**出去**的請求
- `<`：收**回來**的回應標頭
- 沒有符號（第 46 行）：回應內容，這是唯一寫到**標準輸出**的一行，其他全部寫到標準錯誤

整趟旅程可以分成 **12 站**。

---

## 第 1 站：shell 把指令交給 Python

你按下 Enter，bash 用空白切開這行字，啟動 Python 直譯器去執行 `main.py`，並把剩下的部分放進 `sys.argv`：

```python
sys.argv = ["main.py", "-v", "-L", "http://127.0.0.1:8000/go"]
```

## 第 2 站：Python 載入 main.py

Python 從 `main.py` 第一行開始執行：

1. [main.py:2-4](../main.py#L2)：載入標準函式庫 `argparse`、`sys`、`urljoin`
2. [main.py:6-12](../main.py#L6)：載入作業自己的 5 個模組。每個模組被 import 時都會從頭執行一遍，但裡面大多是「定義函式、定義類別」，不會真的做事。
3. [main.py:14-15](../main.py#L14)：設定兩個常數，`MAX_REDIRECTS = 20`、`PROGRESS_WIDTH = 40`
4. 定義 `parse_args`、`parse_headers` 等函式（只是定義，還沒執行）
5. [main.py:256-257](../main.py#L256)：因為是直接執行，`__name__ == "__main__"` 成立，呼叫 `main()`

**從這裡開始，程式才真正動起來。**

## 第 3 站：讀懂命令列參數

[main.py:209](../main.py#L209) `args = parse_args()`

`parse_args()`（[main.py:18-43](../main.py#L18)）用 `argparse` 宣告 mycurl 接受哪些參數，再呼叫 `p.parse_args()`，自動讀取 `sys.argv[1:]`，得到：

```python
args.urls        = ["http://127.0.0.1:8000/go"]
args.verbose     = True      # 因為有 -v
args.location    = True      # 因為有 -L
args.request     = None      # 沒有 -X
args.data        = None      # 沒有 -d
args.header      = []        # 沒有 -H
args.output      = None      # 沒有 -o
args.max_time    = None      # 沒有 -m
args.user        = None      # 沒有 --user
args.no_progress = False
```

`argparse` 會自動處理順序：`-v -L 網址` 和 `網址 -L -v` 得到的結果一樣。

## 第 4 站：準備工作

[main.py:210](../main.py#L210) `set_verbose(args.verbose)`：把 `utils.py` 裡的全域變數 `VERBOSE` 設成 `True`。之後每次呼叫 `debug_print()` 都會真的印出訊息。

[main.py:212](../main.py#L212) `headers = parse_headers(args.header)`：沒有 `-H`，所以得到空清單 `[]`。

[main.py:213](../main.py#L213) `body = read_body_data(args.data)`：沒有 `-d`，所以 `body = None`（代表「沒有內容」）。

[main.py:215](../main.py#L215) 決定請求方法：

```python
method = args.request.upper() if args.request else ("POST" if body is not None else "GET")
```

沒有 `-X`，`body` 也是 `None`，所以 **`method = "GET"`**。

[main.py:217-223](../main.py#L217)：沒有 `--user`，`auth_user = None`。

## 第 5 站：拆解網址

[main.py:227](../main.py#L227) 開始對每個網址跑迴圈（這次只有一個）。

[main.py:229](../main.py#L229) `url_parts = parse_url(url)` 進入 [url_parser.py:20](../url_parser.py#L20)：

```
http://127.0.0.1:8000/go
└┬─┘   └───┬───┘ └┬─┘└┬┘
scheme    host   port path
```

得到：

```python
URLParts(scheme='http', host='127.0.0.1', port=8000, path='/go',
         query='', username=None, password=None)
```

[main.py:236-239](../main.py#L236)：網址裡沒有 `帳號:密碼@`，所以不需要認證。

[main.py:241](../main.py#L241) 呼叫 `do_request(...)`，帶著所有準備好的資料進入主要流程。注意 `show_progress_bar` 這個參數，只有指定 `-o` 時才是 `True`，這次是 `False`。

## 第 6 站：組出請求

進入 `do_request`（[main.py:90](../main.py#L90)），先把「目前這一跳」的網址、方法、內容記在 `current_*` 變數裡，接著進入 `while True` 迴圈。這個迴圈每跑一圈就是一次 HTTP 請求，轉址時會再跑一圈。

[main.py:106](../main.py#L106) 印出 **第 1 行** `* Target: http://127.0.0.1:8000/go`。

[main.py:107](../main.py#L107) 呼叫 `build_request()`，進入 [http_request.py:7](../http_request.py#L7)，組出這串位元組：

```
GET /go HTTP/1.1\r\n             18 位元組
Host: 127.0.0.1:8000\r\n         22 位元組
User-Agent: mycurl/1.0\r\n       24 位元組
Connection: close\r\n            19 位元組
\r\n                              2 位元組
                          合計 85 位元組
```

這就是第 11 行 `* Sent 85 bytes` 的 85 的由來。

- `Host` 標頭的值是 `127.0.0.1:8000`。因為 8000 不是 http 的預設連接埠 80，所以要加上 `:8000`（[url_parser.py:66](../url_parser.py#L66)）。
- `Connection: close` 是在請伺服器「回完這次就掛電話」，讓流程單純：一次連線只處理一個請求。

## 第 7 站：建立連線

[main.py:113](../main.py#L113) `use_ssl = False`（因為是 `http` 不是 `https`）。

[main.py:114](../main.py#L114) 建立 `Connection` 物件，[main.py:116](../main.py#L116) 呼叫 `conn.connect("127.0.0.1", 8000, ...)`，進入 [socket_client.py:31](../socket_client.py#L31)：

1. **DNS 查詢**：`socket.getaddrinfo("127.0.0.1", 8000, ...)`。本來就是 IP，所以「查」出來還是自己 → 印出 **第 2 行** `* Resolved 127.0.0.1: 127.0.0.1`
2. **建立 socket 並撥號**：印出 **第 3 行** `* Connecting to 127.0.0.1:8000`，然後 `sock.connect(...)`
3. 撥通了，不是 https 所以跳過 TLS → 印出 **第 4 行** `* Connected to 127.0.0.1:8000`

## 第 8 站：送出請求

[main.py:120](../main.py#L120) 找出 `\r\n\r\n` 的位置，切出「標頭部分」。

[main.py:121](../main.py#L121) `debug_http_head(">", ...)` 把標頭一行一行加上 `>` 印出 → **第 5～9 行**。

[main.py:122](../main.py#L122) 印出 **第 10 行** `* Request body: 0 bytes`。

[main.py:123](../main.py#L123) `conn.send(request_bytes)` → [socket_client.py:88](../socket_client.py#L88) `sock.sendall(data)`，85 個位元組全部送出 → **第 11 行**。

## 第 9 站：接收並解析回應

[main.py:124](../main.py#L124) `response = conn.receive(...)` → [socket_client.py:95](../socket_client.py#L95)。

`receive` 先定義一個小函式 `read_chunk()`，每呼叫一次就執行 `sock.recv(8192)`，最多拿 8192 個位元組。接著把這個函式交給 [http_response.py:91](../http_response.py#L91) 的 `read_response()`。

**從這裡開始，主導權交給解析器。** 解析器需要資料時才呼叫 `read_chunk()`：

1. 解析器要讀第一行，緩衝區是空的 → 呼叫 `read_chunk()` → 收到 133 個位元組 → **第 12 行** `* recv(): 133 bytes`
2. 這 133 個位元組剛好是整份回應。解析器從緩衝區一行一行取出：
   - `HTTP/1.1 302 Found` → 狀態行
   - `Server: ...`、`Date: ...`、`Content-Length: 0`、`Location: chunks` → 標頭
   - 空行 → 標頭結束
3. `_parse_head()`（[http_response.py:133](../http_response.py#L133)）拆出 `status_code = 302`、`reason = "Found"`、`headers = {"server": ..., "date": ..., "content-length": "0", "location": "chunks"}`。標頭名稱一律轉成**小寫**存放。
4. 印出 **第 13～18 行**（加上 `<`）。
5. 302 不是 1xx 中間回應，所以結束「讀標頭」的迴圈。
6. **決定內容怎麼讀**：不是 HEAD、不是 204/304、沒有 `transfer-encoding`，有 `content-length: 0` → **第 19 行** `* Body framing: Content-Length: 0` → 要讀 0 個位元組，等於不用讀。
7. **第 20 行** `* Response body: 0 bytes`，回傳 `Response(302, "Found", {...}, b"", ...)`。

## 第 10 站：關閉連線

不管成功或失敗，[main.py:142-144](../main.py#L142) 的 `finally` 一定會執行 `conn.close()`，把電話掛掉。

## 第 11 站：處理轉址（回到第 6 站再跑一圈）

[main.py:149](../main.py#L149)：`is_redirect(response)` 檢查 302 是否在 `{301, 302, 303, 307, 308}` 裡 → 是。而且有 `-L` → 進入轉址處理。

1. [main.py:150](../main.py#L150) 取出 `location = "chunks"`
2. [main.py:156](../main.py#L156) 轉址次數 +1（現在是 1，沒超過上限 20）
3. [main.py:163](../main.py#L163) **計算下一個網址**：`urljoin("http://127.0.0.1:8000/go", "chunks")`

   `chunks` 是**相對網址**，就像在資料夾 `/` 裡的檔案 `go` 旁邊找 `chunks`，所以結果是 `http://127.0.0.1:8000/chunks`。

4. [main.py:170-175](../main.py#L170)：比較新舊網址的「協定、主機、連接埠」，三個都一樣，是同一個站，所以保留認證資訊（這次本來就沒有）。
5. [main.py:181-186](../main.py#L181)：302 + GET 不需要改方法，維持 GET。
6. 印出 **第 21 行** `* Redirect 302: GET -> GET http://127.0.0.1:8000/chunks`
7. [main.py:192](../main.py#L192) `continue` → **回到 while 迴圈開頭**，對新網址再做一次第 6～10 站。

第二圈的流程跟第一圈一樣，對應 **第 22～32 行**。請求變成 `GET /chunks`，比 `/go` 多 4 個字元，所以送出 89 個位元組。

## 第 12 站：解析分段回應

第二次的回應是 chunked 格式。伺服器實際送出的位元組是：

```
HTTP/1.1 200 OK\r\n                          ┐
Server: BaseHTTP/0.6 Python/3.10.12\r\n       │
Date: Thu, 10 Dec 2026 08:02:14 GMT\r\n       │ 標頭區 147 位元組
Content-Type: text/plain\r\n                  │
Transfer-Encoding: chunked\r\n                │
\r\n                                         ┘
5\r\nhello\r\n                               ← 第 1 段，10 位元組
7\r\n world\n\r\n                            ← 第 2 段，12 位元組
0\r\n\r\n                                    ← 結束段，5 位元組
```

這次資料分**兩批**抵達，所以我們可以看到緩衝區的作用：

1. **第 33 行** `* recv(): 157 bytes`：第一批 = 標頭區 147 + 第 1 段 10 = 157 位元組
2. 解析標頭 → **第 34～39 行**
3. 看到 `transfer-encoding: chunked` → **第 40 行**，進入 `_read_chunked()`（[http_response.py:172](../http_response.py#L172)）
4. 從緩衝區讀一行 `5` → 十六進位的 5 = 十進位的 5 → **第 41 行** `* Chunk size: 5 bytes`
5. 從緩衝區取 5 個位元組 `hello` 放進 body，再讀掉段尾的 `\r\n`
6. 要讀下一段的長度，但**緩衝區空了** → 再呼叫一次 `read_chunk()` → **第 42 行** `* recv(): 17 bytes`（= 第 2 段 12 + 結束段 5）
7. 讀到 `7` → **第 43 行**，取 7 個位元組 ` world\n`（開頭有空白、結尾有換行）
8. 讀到 `0` → **第 44 行** `* Chunk size: 0 bytes` → 這是結束記號，再讀掉最後的空行，結束
9. body = `hello` + ` world\n` = `hello world\n`，共 12 個位元組 → **第 45 行**

> 📌 `recv()` 的次數和每次的位元組數，取決於伺服器怎麼送、網路當下的狀況。你自己跑的時候可能看到 `recv(): 174 bytes` 一次收完，這是正常的。解析器的設計就是**不管資料怎麼切，都能拼回正確結果**。

## 終點：輸出結果

200 不是轉址，所以跳過 [main.py:149](../main.py#L149) 的區塊，來到 [main.py:195-200](../main.py#L195)：

- 沒有 `-o`，所以執行 `sys.stdout.buffer.write(response.body)`，把 `hello world\n` **原封不動**寫到標準輸出 → **第 46 行**
- `sys.stdout.buffer` 是標準輸出的「位元組版本」，可以直接寫 `bytes`，不用先解碼成字串。這樣就算回應是圖片之類的二進位資料，也不會被弄壞。

`do_request` 回傳 `0`，回到 `main()`，[main.py:253](../main.py#L253) `sys.exit(0)`，程式結束，結束碼 0 代表成功。

---

## 全程總整理

```
按 Enter
 │ 1  shell 切參數 → sys.argv
 │ 2  Python 載入 main.py 和 5 個模組，呼叫 main()
 │ 3  argparse：sys.argv → args
 │ 4  決定 method=GET, body=None, headers=[]
 │ 5  url_parser：網址 → URLParts
 ▼
do_request 第 1 圈（/go）
 │ 6  http_request：組出 85 位元組
 │ 7  socket_client：DNS → TCP 連線
 │ 8  sendall 送出
 │ 9  recv 133 位元組 → 解析 → 302, Location: chunks
 │ 10 close
 │ 11 urljoin → /chunks，continue
 ▼
do_request 第 2 圈（/chunks）
 │ 6~8 同上，送出 89 位元組
 │ 12 recv 157 + 17 位元組 → chunked 解析 → hello world\n
 │ 10 close
 ▼
寫到 stdout → sys.exit(0)
```

## 試試看：不加 `-L` 會怎樣？

```bash
python3 main.py -v http://127.0.0.1:8000/go
```

輸出會停在第 20 行 `* Response body: 0 bytes`，而且**螢幕上沒有任何內容**，結束碼仍然是 0。因為：

- 沒有 `-L`，[main.py:149](../main.py#L149) 的條件不成立，不跟隨轉址
- 直接輸出 302 回應的內容，而它的內容是空的
- 「伺服器有回應」就算 HTTP 交換成功，結束碼是 0。真正的 `curl` 也是這樣。

---

接下來第 4～10 章會逐一放大每個檔案。建議從 [第 4 章　main.py](04-main.md) 開始。
