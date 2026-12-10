# 第 12 章　錯誤、結束碼與更多範例

> 這一章是「實戰手冊」：各種參數和各種錯誤，實際跑起來長什麼樣，以及背後是哪段程式碼在處理。
> 以下輸出都是實際執行的結果。需要伺服器的例子，請先執行 `python3 demo_server.py`。

---

## 12.1 結束碼總表

mycurl 的結束碼刻意採用**跟真正的 curl 一樣的數字**，熟悉 curl 的人看到數字就知道發生什麼事。

| 結束碼 | 意思 | 在哪裡產生 | 例子 |
|--------|------|-----------|------|
| `0` | HTTP 交換完成（**包括 404、500**） | [main.py:205](../main.py#L205) | 任何有收到完整回應的情況 |
| `2` | 參數格式錯誤 | argparse 自動處理 | 沒給網址、`-m abc` |
| `3` | 網址錯誤或轉址錯誤 | [main.py:154](../main.py#L154)、[160](../main.py#L160)、[167](../main.py#L167)、[232](../main.py#L232) | `ftp://`、轉址超過 20 次、302 沒有 Location |
| `6` | 查不到主機，或輸入錯誤 | [main.py:52](../main.py#L52)、[72](../main.py#L72)、[129](../main.py#L129) | 主機名稱打錯、`-H` 沒有冒號、`-d @` 的檔案不存在 |
| `7` | 連線失敗 | [main.py:135](../main.py#L135) | 伺服器沒開、TLS 憑證不對 |
| `18` | 回應不完整 | [main.py:138](../main.py#L138) | 說好 5 個位元組，只送 2 個就斷線 |
| `23` | 輸出寫入失敗 | [main.py:203](../main.py#L203) | `-o` 寫到沒有權限的位置 |
| `28` | 逾時 | [main.py:132](../main.py#L132) | `-m 1` 但伺服器 1 秒內沒回應 |
| `56` | 回應格式錯誤 | [main.py:141](../main.py#L141) | 狀態行亂七八糟、chunk 長度不是十六進位 |

📌 **404 的結束碼是 0**。這常讓人意外，但道理是：mycurl 的工作是「完成一次 HTTP 交換」，伺服器回答「找不到」也是一個完整的回答。真正的 curl 預設也是這樣（curl 要加 `-f` 參數才會把 4xx/5xx 當成失敗）。想知道狀態碼，請加 `-v`。

查看結束碼的方法：

```bash
python3 main.py ftp://x/
echo $?
```

## 12.2 錯誤情況實測

### 網址不支援（3）

```text
$ python3 main.py ftp://x/
Error: Invalid URL: Unsupported scheme 'ftp', only http/https allowed
[exit=3]
```

路徑：`url_parser.parse()` 丟出 `ValueError` → `main()` 第 230 行接住。這時還沒開始連線。

### 主機不存在（6）

```text
$ python3 main.py http://no-such-host.invalid/
Error: Could not resolve host 'no-such-host.invalid': [Errno -2] Name or service not known
[exit=6]
```

路徑：`getaddrinfo` 丟出 `socket.gaierror` → 翻譯成 `DNSResolutionError` → `do_request` 第 127 行接住。

（`.invalid` 是專門保留給「保證不存在」用途的網域名稱，很適合拿來測試。）

### 沒有伺服器（7）

```text
$ python3 main.py http://127.0.0.1:8999/
Error: Cannot connect to 127.0.0.1:8999 - [Errno 111] Connection refused
[exit=7]
```

路徑：`sock.connect` 丟出 `OSError` → 翻譯成 `ConnectionRefusedError` → 被 `except ConnError` 接住。

**Connection refused（連線被拒）**：IP 找得到，但那個連接埠上沒有程式在等待連線，作業系統直接拒絕。

### `-H` 格式錯誤（6）

```text
$ python3 main.py -H bad http://127.0.0.1:8000/
Error: malformed header 'bad' (use NAME:VALUE)
[exit=6]
```

路徑：`parse_headers()` 直接 `sys.exit(6)`。這時還沒開始處理網址。

### 回應不完整（18）

需要一台故意中途斷線的伺服器，示範伺服器做不到，所以這個情況由測試 `test_truncated_download_exits_without_printing_partial_body` 驗證（第 11 章）。錯誤訊息是：

```text
Error: Response body ended with 3 bytes left to read
```

而且**標準輸出完全是空的**，已經收到的 `he` 不會被印出來。

## 12.3 各種參數的實際效果

### `-d`：送出內容（自動變成 POST）

```text
$ python3 main.py -v -d 'name=金門' 'http://127.0.0.1:8000/echo?from=demo#section'
* Target: http://127.0.0.1:8000/echo?from=demo
...
> POST /echo?from=demo HTTP/1.1
> Host: 127.0.0.1:8000
> User-Agent: mycurl/1.0
> Connection: close
> Content-Length: 11
> Content-Type: application/x-www-form-urlencoded
>
* Request body: 11 bytes
* Sent 178 bytes
* recv(): 142 bytes
< HTTP/1.1 200 OK
...
< Content-Length: 29
<
* Body framing: Content-Length: 29
* Response body: 29 bytes
method=POST
data=name=金門
```

觀察重點：

- 沒有 `-X`，有 `-d` → 方法是 **POST**（[main.py:215](../main.py#L215)）
- `#section` 不見了，`?from=demo` 保留（[url_parser.py](../url_parser.py)）
- `Content-Length: 11`：`name=` 5 個位元組 + `金門` 6 個位元組
- 自動加上 `Content-Type`（[http_request.py:26-27](../http_request.py#L26)）
- 共送出 178 位元組 = 標頭 167 + 內容 11
- 回應內容 29 位元組：`method=POST\n`（12）+ `data=`（5）+ `name=金門`（11）+ `\n`（1）

### `-X`：指定方法

```text
$ python3 main.py -v -X GET -d 'a=1' http://127.0.0.1:8000/echo
...
> GET /echo HTTP/1.1
...
> Content-Length: 3
>
...
method=GET
data=a=1
```

`-X` 優先於 `-d`。GET 帶內容時，不會自動加 `Content-Type`。

### `-o`：存成檔案，並顯示進度條

```text
$ python3 main.py -d 'a=1' -o result.bin http://127.0.0.1:8000/large
[========================================] 100.0% (10000/10000)
$ wc -c < result.bin
10000
```

進度條其實更新了兩次（8076 → 10000），因為用 `\r` 在同一行覆蓋，最後只看得到 100%。

- 有 `-o` 才會顯示進度條（[main.py:247](../main.py#L247)）
- 加 `--no-progress` 可以關掉
- `wc -c` 是計算檔案位元組數的指令

### `--user`：帳號密碼

```text
$ python3 main.py -v --user alice:secret http://127.0.0.1:8000/echo
...
> Authorization: [redacted]
>
...
method=GET
data=
```

實際送出的是 `Authorization: Basic YWxpY2U6c2VjcmV0`，但 `-v` 畫面上被遮住了（第 9 章）。也可以把帳號密碼寫在網址裡：`http://alice:secret@127.0.0.1:8000/echo`，效果一樣。

### `HEAD`：只要標頭

```text
$ python3 main.py -v -X HEAD http://127.0.0.1:8000/large
...
> HEAD /large HTTP/1.1
...
< Content-Length: 10000
<
* Body framing: no body
* Response body: 0 bytes
```

伺服器說長度 10000，但 mycurl 知道 HEAD 沒有內容，讀完標頭就停（[http_response.py:111](../http_response.py#L111)）。

### `204 No Content`

```text
$ python3 main.py -v http://127.0.0.1:8000/empty
...
< HTTP/1.1 204 No Content
< Server: BaseHTTP/0.6 Python/3.10.12
< Date: Thu, 10 Dec 2026 08:02:14 GMT
<
* Body framing: no body
* Response body: 0 bytes
```

### `404 Not Found`

```text
$ python3 main.py -v http://127.0.0.1:8000/nothing
...
< HTTP/1.1 404 Not Found
...
< Content-Length: 10
<
* Body framing: Content-Length: 10
* Response body: 10 bytes
Not found
[exit=0]
```

結束碼是 0（見 12.1）。

### `-m`：逾時

```bash
python3 main.py -m 5 https://httpbin.org/get
```

設定 5 秒的時間限制。注意它限制的是「**每一次**等待」（連線一次、每次 recv 一次），不是整個指令的總時間。所以如果伺服器每 4 秒送一點資料，就算總共花了 1 分鐘，也不會逾時。

### 多個網址

```bash
python3 main.py http://127.0.0.1:8000/chunks http://127.0.0.1:8000/echo
```

依序處理，兩個網址的內容會接連印出。某一個失敗不影響其他網址，最後的結束碼是最後一個失敗網址的錯誤碼。

### HTTPS（需要網路）

```bash
python3 main.py -v -m 5 https://httpbin.org/get
```

`-v` 會多出一行 `* TLS: TLSv1.3`（或 TLSv1.2），代表加密連線建立成功。

## 12.4 「我打了指令，然後……」決策總覽

```
python3 main.py [參數] 網址...
│
├─ argparse 看不懂參數？                → 印用法，結束碼 2
├─ -H 沒有冒號？                         → 結束碼 6
├─ -d @檔案 讀不到？                     → 結束碼 6
│
└─ 對每一個網址：
    ├─ 網址不合法？                       → 記下 3，換下一個
    └─ do_request：
        ├─ DNS 失敗？                     → 6
        ├─ 連不上 / TLS 失敗？             → 7
        ├─ 逾時？                         → 28
        ├─ 回應不完整？                    → 18
        ├─ 回應格式錯？                    → 56
        ├─ 是轉址且有 -L？
        │    ├─ 沒有 Location？            → 3
        │    ├─ 超過 20 次？               → 3
        │    ├─ 新網址不合法？              → 3
        │    └─ 否則：換站就清掉認證、必要時改成 GET → 再來一次
        ├─ 寫輸出失敗？                    → 23
        └─ 成功                           → 0
```

## 12.5 延伸思考

讀懂程式之後，可以想想這些問題。它們不是錯誤，而是設計上的取捨，適合拿來跟同學或老師討論：

1. **`-H` 的名稱大小寫**：`-H 'user-agent: x'` 不會覆蓋預設的 `User-Agent`，而是多送一個。要怎麼修改 `http_request.build()`，讓覆蓋時不分大小寫？
2. **非 ASCII 標頭（已修正）**：早期版本執行 `-H 'X-Name: 金門'`，或網址含中文時，程式會直接當掉，印出 `UnicodeEncodeError`，結束碼 1。原因是請求用 Latin-1 編碼，而 Latin-1 沒有中文字。修正方式有兩種選擇：「拒絕並報錯」或「想辦法送出」。這份作業選了後者：網址先做百分比編碼（第 5 章），標頭改用 UTF-8（第 6 章）。想想看：兩種選擇各有什麼優缺點？
3. **重複的回應標頭**：伺服器送了兩個 `Set-Cookie`，`headers` dict 裡只會留下最後一個。如果要全部保留，資料結構該怎麼改？
4. **`-m` 的意義**：如何改成「整個指令的總時間上限」？
5. **gzip**：很多網站會用 `Transfer-Encoding: gzip, chunked` 或 `Content-Encoding: gzip` 壓縮內容。要支援的話，要改哪個檔案？

---

下一章：[附錄　名詞表](appendix-glossary.md)
