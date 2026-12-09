# HW1 · mycurl

用 Python 標準函式庫實作 HTTP/1.1 客戶端。從命令列參數、網址解析、建立連線，到組出請求與解析回應，都可以用 `mycurl -v` 觀察。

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

## 每一步怎麼實作

| 步驟 | 實作 |
|------|------|
| **1. 決定請求方法與目標** | [main.py](main.py) 用 `argparse` 讀取旗標。明確指定 `-X` 時採用指定方法，只有 `-d` 時用 POST，其餘預設 GET。[url_parser.py](url_parser.py) 拆出協定、主機、連接埠、路徑和查詢參數。`#` 後的頁內定位資訊不會放進請求。 |
| **2. 組成請求位元組** | [http_request.py](http_request.py) 把請求行、`Host` 等標頭和內容組起來。每行以 `\r\n` 結尾，空行分隔標頭和內容。`Content-Length` 用編碼後的位元組長度計算。 |
| **3. 建立連線並收送資料** | [socket_client.py](socket_client.py) 先用 `getaddrinfo()` 查主機位址，再建立 TCP 連線。HTTPS 會用 `ssl` 建立加密連線並驗證憑證。`sendall()` 負責送出請求，`recv()` 每次取得一批位元組，交給回應解析器。 |
| **4. 判斷回應何時結束** | [http_response.py](http_response.py) 把尚未用到的位元組暫存起來，所以即使標頭被拆到多次 `recv()` 裡也能接回一行。讀完標頭後，用下方規則決定還要讀多少。 |
| **5. 跟隨轉址或輸出內容** | [main.py](main.py) 開啟 `-L` 時，用目前網址補全 `Location`，再走一次請求流程。取得最後的回應後，把內容寫到終端機或 `-o` 指定的檔案。 |

### 回應何時讀完

| 回應情況 | 完成條件 |
|----------|----------|
| `HEAD`、`204`、`304` | 標頭結束即完成。 |
| `Transfer-Encoding: chunked` | 每段先讀十六進位長度，再讀該段內容。長度為零時，讀完後面的空行才結束。 |
| `Content-Length` | 從回應內容讀滿指定的位元組數，讀取進度也用這個長度計算。 |
| HTTP/1.x 回應未提供長度或分段資訊 | 讀到伺服器關閉連線。 |

例如，示範伺服器送出的分段是 `5\r\nhello\r\n7\r\n world\n\r\n0\r\n\r\n`。解析器先取出 5 個位元組的 `hello`，再取出 7 個位元組的 ` world\n`，合起來是 12 個位元組。若連線提早中斷而解析器仍在等待資料，程式會以結束碼 18 回報回應不完整。

### 再看兩個實作細節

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
