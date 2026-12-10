# HW1 · mycurl

`mycurl` 是用 Python 標準函式庫實作的 HTTP/1.1 客戶端，也就是一支能向伺服器發送請求、讀取回應的命令列工具。我們自己組出 HTTP 請求的位元組，透過網路連線送出，再把收到的資料解析成狀態碼、標頭（描述回應的欄位）和內容。

## 每一步怎麼實作

1. **把指令轉成請求方法和網址。** `main.py` 用 `argparse` 讀取命令列參數。有 `-X` 就用指定的方法，否則有 `-d` 就用 POST，其餘用 GET。`url_parser.py` 用 `urlparse()` 拆出主機、連接埠、路徑和查詢參數。網址沒指定連接埠時，HTTP 用 80，HTTPS 用 443。以 `http://127.0.0.1:8000/echo?from=demo#section` 為例，程式連到 `127.0.0.1:8000`，請求目標是 `/echo?from=demo`。 [main.py](main.py)、[url_parser.py](url_parser.py)
2. **把請求組成可以送出的位元組。** `http_request.build()` 先組請求行，例如 `POST /echo?from=demo HTTP/1.1`，接著補上 `Host` 等標頭。每一行用 `\r\n` 換行，標頭和內容以空行隔開。若指定 `-d 'name=金門'`，程式先用 UTF-8 編碼得到 11 個位元組，再據此填入 `Content-Length: 11`。若指定 `-d @filename`，程式則直接讀取檔案的位元組。 [main.py](main.py)、[http_request.py](http_request.py)
3. **建立連線並送出請求。** `Connection.connect()` 用 `getaddrinfo()` 找出主機的網路位址，再透過 `socket`（程式讀寫網路連線的介面）建立 TCP 連線，讓位元組依序傳送。遇到 HTTPS，程式會用 TLS 加密連線並驗證伺服器憑證。請求用 `sendall()` 送出，回應則由 `recv()` 分批讀取，每次最多 8192 個位元組。 [socket_client.py](socket_client.py)
4. **用緩衝區把回應接回來。** 緩衝區是一塊暫存還沒處理完的資料。`_ResponseReader.read_line()` 把每次收到的位元組加進緩衝區，找到 `\r\n` 才取出一整行。假設某次只收到 `Content-Len`，下次才收到 `gth: 5\r\n\r\nhello`，程式仍能讀出完整的 `Content-Length: 5`，並保留 `hello` 給後續的內容讀取。讀完狀態行和標頭後，`read_response()` 依下表決定何時停止。 [http_response.py](http_response.py)
5. **處理轉址並輸出最後的回應。** 開啟 `-L` 時，`do_request()` 用 `urljoin()` 把目前網址和 `Location`（下一站網址的標頭）合成完整網址，再重新連線送出請求。比如 `/go` 回傳 `302` 和 `Location: chunks`，下一次就會請求 `/chunks`。若原本是 POST，302 會將它改成 GET 並清除請求內容，307 則保留原方法及內容。最後把回應內容寫到標準輸出，或以二進位模式寫入 `-o` 指定的檔案。 [main.py](main.py)

### 回應何時讀完

| 回應情況 | 完成條件 |
|----------|----------|
| `HEAD` 請求，或狀態碼 `101`、`204`、`304` | 讀完標頭即停止。 |
| `Transfer-Encoding: chunked` | 每段先將十六進位的長度轉成整數，再讀剛好那麼多位元組和段尾的 `\r\n`。遇到長度 `0` 時，讀過可能出現的尾端標頭，直到空行。 |
| `Content-Length` | 讀滿指定的位元組數就停止。已收到的位元組數除以這個長度，就是下載進度。 |
| HTTP/1.x 回應未提供長度或分段資訊 | 讀到伺服器關閉連線。 |

例如，示範伺服器送出的分段是 `5\r\nhello\r\n7\r\n world\n\r\n0\r\n\r\n`。解析器取出 5 個位元組的 `hello` 和 7 個位元組的 ` world\n`，組成 12 個位元組的回應內容。如果固定長度或分段回應還沒收完，連線就先關閉，程式會以結束碼 18 回報回應不完整。

## 用一條指令看完整流程

在 HW1 目錄開兩個終端機。第一個啟動本機示範伺服器，第二個執行 `mycurl`。

```bash
# 終端機一
python3 demo_server.py

# 終端機二
python3 main.py -v -L http://127.0.0.1:8000/go
```

`/go` 回傳相對網址 `chunks`，`mycurl` 跟隨轉址後，收到一份分成兩段的回應。以下節錄 `-v` 的輸出和最後的內容。

```text
* Target: http://127.0.0.1:8000/go
> GET /go HTTP/1.1
< HTTP/1.1 302 Found
< Location: chunks
* Redirect 302: GET -> GET http://127.0.0.1:8000/chunks
> GET /chunks HTTP/1.1
< HTTP/1.1 200 OK
< Transfer-Encoding: chunked
* Body framing: Transfer-Encoding: chunked
* Chunk size: 5 bytes
* Chunk size: 7 bytes
* Chunk size: 0 bytes
* Response body: 12 bytes
hello world
```

`>` 標記送出的請求，`<` 標記收到的回應標頭，`*` 標記程式做的判斷。這些資訊走標準錯誤輸出，`hello world` 則是寫到標準輸出的回應內容。實際的 `recv()` 次數和每次收到的長度會隨傳輸狀況而變。

### 驗證請求的方法、內容和檔案輸出

```bash
# 請求內容用 UTF-8 編碼。觀察 -v 顯示 POST、查詢參數和 Content-Length: 11
python3 main.py -v -d 'name=金門' 'http://127.0.0.1:8000/echo?from=demo#section'

# 明確指定 GET。伺服器會回傳 method=GET 與 data=a=1
python3 main.py -v -X GET -d 'a=1' http://127.0.0.1:8000/echo

# 送出的內容只有 3 位元組，收到的檔案應有 10000 位元組
python3 main.py -d 'a=1' -o result.bin http://127.0.0.1:8000/large
wc -c < result.bin
```

`name=` 是 5 個 ASCII 位元組，「金門」在 UTF-8 是 6 個位元組，所以第一個請求的內容長度為 11。

## 命令列參數

| 參數 | 說明 |
|------|------|
| `urls` | 要抓取的網址，可傳入多個。 |
| `-X, --request` | 指定 HTTP 方法。 |
| `-H, --header` | 加入 `NAME: VALUE` 標頭，可重複。 |
| `-d, --data` | 傳送內容，可傳入字串或用 `@filename` 讀檔。 |
| `-o, --output` | 將完整回應內容寫入檔案並顯示下載進度。 |
| `-v, --verbose` | 顯示連線、請求標頭、回應標頭和讀取方式。 |
| `-L, --location` | 跟隨 301、302、303、307、308 轉址，最多 20 次。301／302 會把 POST 轉為 GET，303 會改用 GET（HEAD 保留），307／308 保留原方法與內容。 |
| `-m, --max-time` | 設定連線與各次 socket 操作的逾時秒數。 |
| `--user` | 提供 Basic Auth 使用者資訊，也支援從網址讀取使用者資訊。 |
| `--no-progress` | 停用下載進度。 |

結束碼 `0` 代表 HTTP 交換及輸出完成，伺服器送回的狀態（例如 `404`）可以用 `-v` 查看。錯誤結束碼包括 `3` 網址或轉址錯誤、`6` 名稱解析或輸入錯誤、`7` 連線或傳輸失敗、`18` 回應提前結束、`23` 輸出失敗、`28` 逾時和 `56` 回應格式無法解析。

測試資料、預期結果與執行方式見 [README-testing.md](README-testing.md)。
