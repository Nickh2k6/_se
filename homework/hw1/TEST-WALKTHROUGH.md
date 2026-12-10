# HW1 `mycurl` 測試導讀

這份導讀以目前的 HW1 程式為準。你可以先沿著一次請求認識函式，再挑一個測試，看它送了什麼、解析器怎麼讀、最後驗證了什麼。全文涵蓋 15 項自動測試、程式內建範例和手動示範。

在 `homework/hw1` 執行全部測試，或只執行想對照的一例。

```bash
python3 -B -m unittest -v
python3 -B -m unittest -v test_mycurl.CliTests.test_short_post_gets_full_response_and_uses_response_length
```

## 先看共用的請求流程

1. **`main()` 準備參數。** `parse_args()` 讀命令列。`set_verbose()` 根據 `-v` 開關追蹤資訊。`parse_headers()` 把 `-H` 拆成標頭名稱和值。`read_body_data()` 把 `-d` 的文字轉成 UTF-8 位元組，或在參數以 `@` 開頭時讀取檔案的原始位元組。`main()` 依序選用 `-X` 指定的方法、有 `-d` 時的 `POST`、預設的 `GET`。 [main.py](main.py#L208)、[utils.py](utils.py#L6)
2. **`parse_url()` 拆網址，`do_request()` 組請求。** `parse_url` 是 `url_parser.parse` 在 `main.py` 裡的名稱。它用 `urlparse()` 拆出主機、路徑等欄位，再用 `percent_encode()` 將路徑及查詢中的中文和空白轉成網址可用的格式，例如空白會變成 `%20`。`do_request()` 呼叫 `build_request()`，也就是 `http_request.build()`。這個函式用 `format_host()` 組出 `Host`，接好請求行、標頭（描述訊息的欄位）、空行與內容，回傳可送出的位元組。 [url_parser.py](url_parser.py#L15)、[main.py](main.py#L90)、[http_request.py](http_request.py#L7)
3. **`Connection` 收送。** `connect()` 查主機位址並建立連線。`send()` 用 `sendall()` 送出請求。`receive()` 把內部的 `read_chunk()` 交給 `read_response()`，讓解析器需要資料時才呼叫它。每次 `read_chunk()` 會用 `recv()` 從連線讀一批位元組。啟用 `-v` 時，`debug_http_head()` 印出請求與回應的標頭，`debug_print()` 印出程式的判斷，兩者都寫到標準錯誤輸出。 [socket_client.py](socket_client.py#L31)、[utils.py](utils.py#L11)
4. **`read_response()` 解析回應。** `_ResponseReader` 持有一塊緩衝區，也就是暫存尚未處理的位元組。`read_line()` 找到 `\r\n` 才取出一整行，直到空行表示標頭讀完。`_parse_head()` 拆出狀態碼，並將標頭名稱轉成小寫。然後 `read_response()` 判斷要讀固定長度、分段讀取、讀到對方關閉連線，或直接結束。完成後，它回傳含狀態碼、標頭及內容的 `Response`。 [http_response.py](http_response.py#L24)、[http_response.py](http_response.py#L91)
5. **`do_request()` 關閉連線、轉址或輸出。** `finally` 會呼叫 `close()`。若 `is_redirect()` 判定是轉址且有 `-L`，`get_redirect_url()` 取出新位置，`urljoin()` 補全網址，迴圈回到步驟 2。否則把完整回應寫到標準輸出，或寫入 `-o` 指定的檔案。最後 `main()` 用 `sys.exit()` 回傳結束碼。 [main.py](main.py#L142)、[http_response.py](http_response.py#L191)、[main.py](main.py#L194)

### 測試怎麼模擬網路

`ScriptedSocket` 是測試用的假連線。`sendall()` 把送出的資料記入 `sent`，讓你能檢查實際組好的請求。`recv()` 每次回傳預先排好的一批資料，並把 `read_count` 加一。清單用完後，它回傳 `b""`，表示對方已結束傳送。測試可以自由安排一整份回應一次交回，或每次只交一個位元組。這個假連線依照測試提供的批次回傳，真實 `recv(size)` 則最多讀 `size` 個位元組。 [test_mycurl.py](test_mycurl.py#L10)

`CliTests.run_cli()` 暫時換掉 `Connection.connect()`，讓每次連線取得下一個 `ScriptedSocket`。它也用記憶體接住標準輸出 `stdout`、標準錯誤輸出 `stderr` 和 `SystemExit` 的結束碼。這組測試會走過 `main()`、組請求、`send()`、`receive()` 和輸出。`ResponseTests` 則從 `read_response()` 開始，直接把假連線交給解析器。 [test_mycurl.py](test_mycurl.py#L27)、[test_mycurl.py](test_mycurl.py#L94)

## 第一部分　8 項命令列測試

### 1. 送出 3 個位元組，讀完 10,000 個位元組

1. `run_cli(["-v", "-d", "a=1"], [peer])` 讓 `read_body_data()` 得到 `b"a=1"`。`main()` 選擇 `POST`，`build_request()` 組出 `POST /start?x=1 HTTP/1.1` 和請求標頭 `Content-Length: 3`。網址的 `#section` 是頁內定位資訊，請求行只帶路徑和查詢參數。
2. `send()` 把請求交給 `peer.sendall()`。`receive()` 開始讀回應，第一批有回應標頭和 8,000 個 `x`，第二批有 2,000 個 `x`。`read_line()` 取出標頭後，先收到的 8,000 個 `x` 留在緩衝區。
3. `read_response()` 用 `_content_length()` 讀出回應標頭的 `10000`。`copy_body()` 透過 `read_up_to()` 先取出緩衝區的 8,000 個，再向 `recv()` 要下一批。讀滿 10,000 個就結束，整份內容交給 `do_request()` 輸出。
4. 測試檢查結束碼 `0`、完整的 10,000 個 `x`、`recv()` 剛好兩次、送出的是 POST 且請求長度為 3，以及追蹤資訊顯示回應長度為 10,000。請求和回應的 `Content-Length` 各自描述自己的內容。

[測試程式](test_mycurl.py#L114)、[讀取固定長度](http_response.py#L121)、[copy_body()](http_response.py#L55)

### 2. `-X GET` 搭配 UTF-8 內容

1. `read_body_data()` 把 `name=金門` 轉成 UTF-8。`name=` 佔 5 個位元組，「金門」佔 6 個，因此內容長度是 11。
2. 明確提供了 `-X GET`，`main()` 選 `GET`。`build_request()` 仍會附上 11 個位元組的內容與 `Content-Length: 11`。這次 GET 使用的預設設定沒有自動加 `Content-Type`。
3. 假伺服器回 `204 No Content`，`read_response()` 在標頭後結束。測試檢查結束碼 `0`，以及 `peer.sent[0]` 的開頭是 `GET /start?x=1 HTTP/1.1`、標頭有長度 11、末尾是原本的 UTF-8 內容。

[測試程式](test_mycurl.py#L127)、[read_body_data()](main.py#L59)、[請求內容相關標頭](http_request.py#L21)

### 3. 相對轉址遇到 `302` 或 `307`

1. 兩個子案例的第一輪都送出 `POST /start?x=1`，內容是 `a=1`。第一個假連線回 `Location: next?y=2` 和 `Content-Length: 0`。解析器讀完標頭後即可回傳這份空內容的回應。
2. `do_request()` 關閉第一條連線，因為有 `-L`，會用 `urljoin()` 把相對位置補成 `http://127.0.0.1:8000/next?y=2`。遇到 `302` 時，它把 `POST` 改成 `GET` 並清除內容。遇到 `307` 時，第二個請求仍用 `POST` 和 `a=1`。
3. 第二個假連線都回 `200` 和 `Content-Length: 2`，`copy_body()` 讀到 `b"OK"` 就完成。測試檢查兩例都以 `0` 結束、輸出 `OK`，並用 `\r\n\r\n` 拆開第二次送出的請求，確認請求行和內容符合各自的轉址規則。

[測試程式](test_mycurl.py#L135)、[轉址處理](main.py#L149)

### 4. 下載途中中斷，標準輸出保持空白

1. `main()` 用預設 `GET` 送出請求。假伺服器宣告 `Content-Length: 5`，實際提供的內容只有 `b"he"`。
2. `copy_body()` 收下 2 個位元組，`remaining` 變成 3。下一次 `read_up_to(3)` 得到 `b""`，所以 `copy_body()` 丟出 `IncompleteResponseError`。
3. `do_request()` 捕捉例外，把錯誤寫到 `stderr`，回傳結束碼 `18`，並在 `finally` 關閉連線。測試確認標準輸出是 `b""`，錯誤訊息包含 `3 bytes left to read`。寫出完整回應的程式碼在 `receive()` 成功返回之後才會執行。

[測試程式](test_mycurl.py#L148)、[copy_body()](http_response.py#L55)、[例外處理](main.py#L126)

### 5. 跨站轉址時移除認證與 Cookie

1. `parse_headers()` 解開兩個 `-H`，第一輪帶著測試提供的 `Authorization` 和 `Cookie`。`debug_http_head()` 印出追蹤資訊時，會把這類欄位的值改顯示為 `[redacted]`。
2. 第一個假連線回 `302`，`Location` 指向 `http://127.0.0.1:8001/next`。`do_request()` 比較協定、主機和連接埠。這裡連接埠從 `8000` 變成 `8001`，所以第二輪送出前會移除 `Authorization` 與 `Cookie`，`format_host()` 則組出新的 `Host`。
3. 第二輪回 `204`，解析器讀完標頭後完成。測試檢查第一輪確實送出了測試用的認證標頭，第二輪 `Host` 是 `127.0.0.1:8001`，而且沒有上述兩個欄位。追蹤訊息中只顯示遮蔽後的認證值。

[測試程式](test_mycurl.py#L154)、[站點比對](main.py#L169)、[追蹤資訊遮蔽](utils.py#L17)

### 6. `-H` 的中文標頭用 UTF-8 送出

1. `parse_headers()` 從 `-H 'X-Name: 金門'` 取出 `X-Name` 和 `金門`。`build_request()` 加入該標頭，並將請求行與標頭用 UTF-8 編碼。
2. `debug_http_head()` 先用 UTF-8 解碼準備顯示的資料，因此 `-v` 會印出 `> X-Name: 金門`。`send()` 送出原本的 UTF-8 位元組。假伺服器回 `204`，解析器在標頭後結束。
3. 測試分別比對 `peer.sent[0]` 的 UTF-8 位元組和 `trace` 裡的中文文字，並確認結束碼 `0`。這兩個檢查分別驗證網路上的資料和終端機上看到的文字。

[測試程式](test_mycurl.py#L172)、[請求 UTF-8 編碼](http_request.py#L43)、[debug_http_head()](utils.py#L17)

### 7. 路徑和查詢參數內的中文與空白

1. 輸入路徑及查詢是 `/金門/a%20b?q=金 門&x=1#top`。`parse_url()` 分開處理路徑和查詢，`percent_encode()` 將「金門」轉成 `%E9%87%91%E9%96%80`，空白轉成 `%20`。保留字元中有 `%`、`&` 和 `=`，因此既有的 `a%20b` 以及查詢欄位的分隔符會保留。
2. `build_request()` 用 `?` 接起路徑和查詢。`#top` 是頁內定位資訊，程式組請求時只取路徑和查詢。`send()` 送出後，假伺服器回 `204`，解析器在標頭後結束。
3. 測試確認結束碼 `0`，並逐位元組比對送出的第一行，預期如下。

```text
GET /%E9%87%91%E9%96%80/a%20b?q=%E9%87%91%20%E9%96%80&x=1 HTTP/1.1
```

[測試程式](test_mycurl.py#L179)、[percent_encode()](url_parser.py#L15)、[路徑與查詢組裝](http_request.py#L10)

### 8. 已編碼的轉址網址保留原樣

1. 第一輪送預設的 `GET`，假連線回 `302`、`Location: /%E9%87%91`、`Content-Length: 0`。`read_response()` 讀完這份空內容的回應，`get_redirect_url()` 取出已編碼的路徑。
2. `urljoin()` 補成完整網址。`parse_url()` 再次呼叫 `percent_encode()`，而 `%` 在保留清單中，所以 `/%E9%87%91` 保持原樣。
3. 第二輪送出的第一行是 `GET /%E9%87%91 HTTP/1.1`。假伺服器回 `204` 後，程式結束。測試比對第二次的請求行和結束碼 `0`。

[測試程式](test_mycurl.py#L189)、[保留字元設定](url_parser.py#L11)、[相對網址補全](main.py#L161)

## 第二部分　7 項回應解析測試

這一組直接呼叫 `read_response()`。想知道例外在哪裡發生時，可以先看測試用的回應字串，再找下面列出的函式。

### 9. 同一份分段回應，一次全到或逐位元組到達

1. 測試對同一份回應跑兩輪。第一輪 `recv()` 一次拿到整份回應。第二輪每次只拿到一個位元組，所以連 `\r` 和 `\n` 都會分開。
2. `read_line()` 會累積收到的資料，找不到行尾時，記下舊緩衝區的最後一個位置。收到新資料後從那裡繼續找，才能抓到剛好跨兩次讀取的 `\r\n`。`_parse_head()` 讀出 `Transfer-Encoding: Chunked`，`read_response()` 將值轉小寫後選擇 `_read_chunked()`。
3. `_read_chunked()` 讀到 `5;demo=yes`，取分號前的 `5` 作為段長。`copy_body()` 收集 `hello`，`read_chunk_ending()` 取走這一段後的 `\r\n`。下一段長度 `7`，收集 `b" world\n"`。遇到 `0` 後，用 `read_line()` 讀過 `X-Demo: end` 這一行尾端標頭，直到空行結束。
4. 兩輪都必須得到 `b"hello world\n"`，而 `read_count` 必須等於測試提供的資料批數。等到分段終止符和尾端空行收齊，解析器就能停止，無須再多讀一次來等對方關閉連線。

[測試程式](test_mycurl.py#L28)、[read_line()](http_response.py#L29)、[_read_chunked()](http_response.py#L172)

### 10. 回應不完整的三個子案例

| 輸入到哪裡中斷 | 走到哪個函式 | 何時判定不完整 |
| --- | --- | --- |
| `Content-Length: 5` 只收到 `he` | `read_response()` → `_content_length()` → `copy_body()` | 內容還差 3 個位元組時，`read_up_to()` 已經取不到資料。 |
| 分段長度 `5`，段內只收到 `he` | `read_response()` → `_read_chunked()` → `copy_body()` | 這一段還差 3 個位元組時，對方就結束傳送。 |
| 收完長度 `2` 的 `he`，最後只有 `0\r\n` | `_read_chunked()` → `read_line()` | 零長度列已經讀完，仍要讀到結束尾端標頭的空行。資料先用完，`read_line()` 找不到下一個 `\r\n`。 |

三例都用 `assertRaises(IncompleteResponseError)` 檢查例外類型。在完整的命令列流程中，同一類例外由 `do_request()` 換成結束碼 `18`，對應第一部分第 4 例。

[測試程式](test_mycurl.py#L40)、[copy_body()](http_response.py#L55)、[零段長處理](http_response.py#L179)

### 11. `HEAD`、`204` 和 `304` 讀完標頭就停

1. 三個子案例分別是 `HEAD` 收到 `200`、`GET` 收到 `204`、`GET` 收到 `304`。測試都提供 `Content-Length: 300`，故意讓解析器面對有長度欄位的回應。
2. `read_response()` 把請求方法和狀態碼一起判斷。`HEAD` 只取得標頭，`204` 代表沒有內容，`304` 代表資源未修改，這三例都走「標頭結束即完成」的分支。
3. 測試檢查 `body == b""` 且 `read_count == 1`。第一次已收齊標頭，程式不會繼續等待那 300 個位元組。

[測試程式](test_mycurl.py#L51)、[無內容判斷](http_response.py#L108)

### 12. `100 Continue` 後還有正式的 `200 OK`

1. 第一批資料同時含有完整的 `100 Continue` 標頭和下一份 `200 OK` 的狀態行。`read_line()` 取出 `100` 那份回應時，把 `200 OK` 留在緩衝區。
2. `read_response()` 把 `100` 視為中間回應，繼續執行讀標頭的迴圈。下一輪從同一塊緩衝區拿到 `200 OK`，再讀第二批資料裡的 `Content-Length: 2` 和 `OK`。
3. `_content_length()` 得到 `2`，`copy_body()` 讀滿後回傳。測試檢查最終狀態碼 `200`、內容 `b"OK"`，以及整個過程剛好讀了兩批。

[測試程式](test_mycurl.py#L61)、[讀取中間回應的迴圈](http_response.py#L91)

### 13. 沒有長度欄位，用關閉連線判定結束

1. 第一批是 `HTTP/1.0 200 OK`、空行和 `hel`，第二批是 `lo`。`_parse_head()` 接受 HTTP/1.0 的狀態行，`read_response()` 發現回應沒有固定長度或分段資訊，呼叫 `copy_body(body, None, ...)`。
2. `copy_body()` 依序收下 `hel` 和 `lo`。第三次 `recv()` 得到 `b""`，代表對方結束傳送，所以正常停止。
3. 測試檢查輸出為 `b"hello"` 且 `read_count == 3`。這個案例的回應沒有給總長度，第三次讀取才讓解析器知道已經讀完。

[測試程式](test_mycurl.py#L71)、[讀到連線關閉的分支](http_response.py#L125)、[copy_body()](http_response.py#L55)

### 14. 分段內容後面接到錯誤的行尾

1. 回應宣告分段傳輸，送出 `2\r\nhe!\r\n`。`_read_chunked()` 把 `2` 解成段長，`copy_body()` 取出兩個位元組 `he`。
2. `read_chunk_ending()` 預期接下來兩個位元組是 `\r\n`，實際取到 `!\r`，於是丟出 `ResponseError`。
3. 測試用 `assertRaisesRegex()` 同時檢查例外類型，以及訊息包含 `Missing CRLF`。`CRLF` 是 HTTP 使用的兩個換行位元組 `\r\n`。

[測試程式](test_mycurl.py#L76)、[read_chunk_ending()](http_response.py#L74)

### 15. 回應給出互相衝突的長度資訊

| 子案例 | 函式怎麼判斷 |
| --- | --- |
| `Content-Length: 1` 和 `Content-Length: 2` | `_parse_head()` 先合併成 `1, 2`。`_content_length()` 將兩個數字轉成整數，發現有兩種不同長度，因此丟出 `ResponseError`。 |
| 同時有 `Transfer-Encoding: chunked` 與 `Content-Length: 1` | `read_response()` 在決定怎麼讀內容時看到兩種長度來源並存，立即丟出 `ResponseError`。 |

兩種情況都在讀完標頭後就能判定，測試用 `assertRaises(ResponseError)` 確認結果。完整的命令列流程會把這類格式錯誤換成結束碼 `56`。

[測試程式](test_mycurl.py#L83)、[_parse_head()](http_response.py#L133)、[_content_length()](http_response.py#L158)、[命令列例外處理](main.py#L136)

## 第三部分　各模組內建的範例

### `url_parser.py` 的 6 個網址案例

執行 `python3 -B url_parser.py` 時，檔案末尾的迴圈逐一呼叫 `parse(url, base_url=base)`，再將結果和預先寫好的 `URLParts`（拆開後的網址欄位）比較。這些案例到網址解析為止。

| 案例 | 各函式做什麼 | 預期結果 |
| --- | --- | --- |
| 1. `http://example.com` | `urlparse()` 拆出主機。`parse()` 補 `http` 的預設連接埠與空路徑的預設值。 | 連接埠 `80`、路徑 `/`、空查詢參數。 |
| 2. `https://example.com:8443/path` | `parse()` 優先採用網址寫明的連接埠，並呼叫 `percent_encode()` 處理路徑。 | 協定 `https`、連接埠 `8443`、路徑 `/path`。 |
| 3. 網址帶測試用的身分資訊、`/q?q=1#frag` | `urlparse()` 分別拆出身分資訊、路徑、查詢和頁內定位。`parse()` 把身分資訊存入獨立欄位。 | 路徑 `/q`、查詢 `q=1`，頁內定位 `frag` 不進入 `URLParts`。 |
| 4. 再一次 `http://example.com` | 目前的測試清單重複放入第 1 個輸入，會再跑一次相同的 `parse()`。 | 和第 1 個案例相同。 |
| 5. 用 `http://example.com:8080/old/path` 當基準，解析 `/new/path` | `urljoin()` 先補成完整網址，`urlparse()` 再拆新網址的欄位。 | 保留同一主機和連接埠 `8080`，路徑為 `/new/path`。 |
| 6. `/金門?q=金 門&a=%20` | `percent_encode()` 分別把中文路徑和含空白的查詢轉碼，並保留既有的 `%20`。 | 路徑 `/%E9%87%91%E9%96%80`，查詢 `q=%E9%87%91%20%E9%96%80&a=%20`。 |

[6 個案例](url_parser.py#L79)、[parse()](url_parser.py#L20)

### `http_request.py` 的 4 種請求

執行 `python3 -B http_request.py` 時，每一例都把同一個 `URLParts` 交給 `build()`。`format_host()` 產生 `example.com`，路徑與查詢組成 `/api/test?q=1`，最後 `repr()` 印出請求的位元組表示，讓你看到 `\r\n` 和請求內容。這裡停在組好請求的階段。

| 案例 | `build()` 怎麼處理 | 輸出中應看到 |
| --- | --- | --- |
| 1. 一般 `GET` | 建立預設標頭，組好請求行和最後的空行。 | `GET /api/test?q=1 HTTP/1.1`，空行後沒有內容。 |
| 2. `POST` 加表單文字 | 將 `name=alice&age=20` 用 UTF-8 編碼，計算長度，套用預設表單格式。 | `Content-Length: 17`、`Content-Type: application/x-www-form-urlencoded`，最後接上表單內容。 |
| 3. `PUT` 加二進位內容 | 保留原有的 `b"\x00\x01\x02"`，計算長度並採用呼叫端指定的格式。 | `Content-Length: 3`、`Content-Type: application/octet-stream`，最後跟著三個原始位元組。 |
| 4. `GET` 加自訂標頭 | 把 `user_headers` 的 `Accept` 加到標頭字典，再一起轉成位元組。 | `Accept: text/html`。 |

[4 個案例](http_request.py#L61)、[build()](http_request.py#L7)

### `http_response.py` 的 5 個解析案例

執行 `python3 -B http_response.py` 時，每一例呼叫 `parse(raw_bytes)`。這個函式用 `BytesIO` 把現成的位元組當成可以逐步讀取的來源，再交給同一個 `read_response()`。

| 案例 | 逐步對照函式 | 預期結果 |
| --- | --- | --- |
| 1. `200`，固定長度 `5` | `read_line()` 讀標頭，`_content_length()` 得到 `5`，`copy_body()` 取出緩衝區中的 `hello`。 | 狀態碼 `200`，內容 `b"hello"`。 |
| 2. `200`，分段長度 `5`、`6`、`0` | `_read_chunked()` 先取 `hello`，再取 ` world`。分別用 `read_chunk_ending()` 吃掉段尾換行，最後讀到零段及空行。 | `b"hello world"`，共 11 個位元組。這份範例的最後一個字元是 `d`。 |
| 3. `204 No Content` | `read_response()` 看到 `204`，標頭結束後直接回傳空內容。 | `b""`。 |
| 4. 標頭只到 `Content-Type` 就中斷 | `read_line()` 找不到該行的 `\r\n`，而且來源已讀空。 | 拋出 `IncompleteResponseError`。 |
| 5. 標頭大小寫 | `_parse_head()` 將 `Content-Type` 和 `X-Custom-Header` 轉成小寫。回應沒有長度欄位，`copy_body()` 讀到來源用完後正常收尾。 | 回應字典可以用 `content-type` 和 `x-custom-header` 查到欄位。 |

[5 個案例](http_response.py#L199)、[parse() 和 read_response()](http_response.py#L85)

### `socket_client.py` 的 HTTP 與 HTTPS 連線範例

`python3 -B socket_client.py` 會分別嘗試用 HTTP 的連接埠 `80`，以及 HTTPS 的連接埠 `443` 連到 `httpbin.org`。兩例都直接把寫好的 `GET /ip` 位元組傳給 `send()`，經 `receive()` 和 `read_response()` 讀完，再把內容轉成文字顯示並呼叫 `close()`。HTTPS 那例的 `connect()` 另外使用 `ssl.create_default_context()` 和 `wrap_socket()` 建立 TLS 加密連線，並驗證憑證與主機名稱。這兩例需要外網，適合用來觀察實際網路交換。 [HTTP 範例](socket_client.py#L137)、[HTTPS 範例](socket_client.py#L152)、[TLS 建立流程](socket_client.py#L71)

## 第四部分　用本機伺服器對照整段程式

先在第一個終端機執行 `python3 -B demo_server.py`，再從另一個終端機執行下列命令。伺服器依請求方法呼叫 `do_GET`、`do_POST` 或 `do_HEAD`，三者都指向 `_handle_request()`。這個函式先依請求的 `Content-Length` 讀取內容，再按路徑選擇回應。 [demo_server.py](demo_server.py#L10)、[方法分派與伺服器入口](demo_server.py#L54)

### `/go` → `/chunks` 完整走一遍

```bash
python3 -B main.py -v -L http://127.0.0.1:8000/go
```

1. `do_request()` 組好 `GET /go`，透過 `connect()` 和 `send()` 送出。伺服器 `_handle_request()` 找到 `/go`，用 `_send_fixed(302, location="chunks")` 回傳 `302 Found`、`Content-Length: 0`、`Location: chunks`。
2. `receive()` 把回應交給 `read_response()`。`_parse_head()` 讀出標頭，`_content_length()` 得到 `0`，所以 `copy_body()` 立即結束。`do_request()` 關閉第一條連線，再用 `get_redirect_url()` 和 `urljoin()` 找到 `/chunks`。`continue` 讓它進入下一輪，重新組好並送出 `GET /chunks`。
3. 伺服器 `_send_chunks()` 回傳 `200` 與 `Transfer-Encoding: chunked`，接著送出 `b"5\r\nhello\r\n7\r\n world\n\r\n0\r\n\r\n"`。這裡的段長是 `5` 和 `7`，因為第二段包含最後的 `\n`。
4. `_read_chunked()` 用 `read_line()` 讀段長。`copy_body()` 依段長從 `read_up_to()` 取出內容，`read_chunk_ending()` 驗證並取走段尾。遇到 `0` 後，`read_line()` 再讀到空行，分段回應就完成了。`do_request()` 關閉第二條連線，再將 `b"hello world\n"` 共 12 個位元組寫到標準輸出。

[兩個伺服器路徑](demo_server.py#L15)、[轉址流程](main.py#L149)、[分段解析](http_response.py#L172)

### `/echo`、`/large`、`/empty` 的變化

| 要觀察的案例 | 指令 | 送出到讀完的流程 |
| --- | --- | --- |
| 中文內容與查詢參數 | `python3 -B main.py -v -d 'name=金門' 'http://127.0.0.1:8000/echo?from=demo#section'` | `read_body_data()` 編碼出 11 個位元組。`build_request()` 送出 `POST /echo?from=demo`。`_handle_request()` 收完內容後，`_send_fixed()` 回傳方法和原始內容。`copy_body()` 按回應長度讀滿 29 個位元組，終端機顯示 `method=POST` 和 `data=name=金門`。 |
| 明確指定 `GET` 並附內容 | `python3 -B main.py -v -X GET -d 'a=1' http://127.0.0.1:8000/echo` | `main()` 採用 `-X`，`build_request()` 附上 3 個位元組。伺服器回傳 `method=GET` 和 `data=a=1`，客戶端依回應的 `Content-Length` 讀完。 |
| 下載存成檔案 | `python3 -B main.py -d 'a=1' -o result.bin http://127.0.0.1:8000/large` | 客戶端送出 3 個位元組。`_send_fixed()` 回 10,000 個 `x`。`copy_body()` 每次累積資料後呼叫 `show_progress()`，以回應的 10,000 個位元組計算百分比，最後用二進位模式寫檔。執行 `wc -c < result.bin` 可確認檔案是 `10000` 個位元組。 |
| 沒有回應內容 | `python3 -B main.py -v http://127.0.0.1:8000/empty` | `_send_fixed(204)` 只送標頭。`read_response()` 根據 `204` 結束讀取，標準輸出為空，`-v` 會顯示 `Body framing: no body`。 |
| 只要標頭 | `python3 -B main.py -v -X HEAD http://127.0.0.1:8000/large` | `_send_fixed()` 仍寫出 `Content-Length: 10000`，並依 `HEAD` 跳過內容。`read_response()` 也用方法識別這個情況，讀完標頭即結束。 |

[README 實測命令](README.md#驗證請求的方法內容和檔案輸出)、[伺服器各路徑](demo_server.py#L10)、[show_progress()](main.py#L76)

### 教學手冊裡的其他操作

| 操作 | 對照程式碼和結果 |
| --- | --- |
| `/go` 省略 `-L` | `receive()` 讀完 `302`，`do_request()` 因為 `follow_redirects` 關閉而走輸出分支。這份回應的內容長度是 `0`，所以看到 `-v` 的標頭，標準輸出為空。 [do_request()](main.py#L149) |
| 把 `/chunks` 的輸出用 `> out.txt` 存起來 | `sys.stdout.buffer.write()` 寫出的內容會被終端機的 shell（解讀指令的程式）導向檔案。`-v` 仍走 `stderr`，所以終端機仍會顯示追蹤資訊。 [輸出分支](main.py#L194)、[debug_print()](utils.py#L11) |
| 用 `--user` 呼叫 `/echo` | `main()` 讀取認證資訊，`do_request()` 呼叫 `build_basic_auth_header()`，用 Base64 把資料轉成能放在標頭的文字。`debug_http_head()` 遮蔽顯示值，`/echo` 仍只回傳請求方法與內容。 [main()](main.py#L217)、[build_basic_auth_header()](http_request.py#L53)、[debug_http_head()](utils.py#L17) |
| 直接請求不存在的路徑，例如 `/nothing` | `_handle_request()` 選擇 `404` 並回傳 `b"Not found\n"`。`read_response()` 依 `Content-Length: 10` 讀滿，`do_request()` 正常輸出並回 `0`。結束碼 `0` 表示此次 HTTP 交換與輸出完成，HTTP 狀態碼仍為 `404`。 [伺服器預設路徑](demo_server.py#L28)、[輸出與結束碼](main.py#L194) |
| 請求 `/金門?q=金 門` | `percent_encode()` 把中文和空白轉成百分號格式，`build_request()` 把轉好的路徑與查詢組成請求行。示範伺服器沒有對應路徑，所以回 `404`，可用 `-v` 觀察實際送出的請求。 [percent_encode()](url_parser.py#L15)、[伺服器路徑](demo_server.py#L10) |
| 同一條指令請求 `/chunks` 和 `/echo` | `main()` 逐一呼叫 `do_request()`，第一份回應走 `_read_chunked()`，第二份走固定長度。兩份內容依序寫到標準輸出。如果有網址回傳非零結束碼，`main()` 會記下最近一次的非零值，並繼續處理後面的網址。 [網址迴圈](main.py#L225)、[回應讀取分支](http_response.py#L108) |

### 手動錯誤範例停在哪一步

| 情況 | 函式執行順序 | 結果 |
| --- | --- | --- |
| `ftp://x/` | `parse_url()` 發現協定不支援並丟出 `ValueError`，由 `main()` 接住。 | 結束碼 `3`，還沒建立連線。 |
| `-H bad` | `parse_headers()` 找不到分隔名稱和值的冒號，直接呼叫 `sys.exit(6)`。 | 結束碼 `6`，還沒組請求。 |
| 主機名稱無法解析 | `connect()` 的 `getaddrinfo()` 失敗，轉成 `DNSResolutionError`，由 `do_request()` 接住。 | 結束碼 `6`，還沒送出請求。 |
| 本機指定的連接埠上沒有伺服器，連線被拒 | `socket.connect()` 失敗，`connect()` 回報連線錯誤，`do_request()` 接住後關閉連線物件。 | 結束碼 `7`。 |
| 回應內容還差 3 個位元組就斷線 | `copy_body()` 丟出 `IncompleteResponseError`，`do_request()` 回報失敗。這個情況可重跑第一部分第 4 例。 | 結束碼 `18`，標準輸出是空的。 |

[錯誤示範](book/12-errors-and-examples.md#122-錯誤情況實測)、[命令列例外處理](main.py#L126)

### 手動 HTTPS 與逾時

```bash
python3 -B main.py -v -m 5 https://httpbin.org/get
```

`parse_url()` 以 HTTPS 的預設連接埠 `443` 建立目標。`do_request()` 將 `use_ssl=True` 和 `timeout=5` 交給 `connect()`。連上後，`wrap_socket()` 做 TLS 握手，也就是在收送 HTTP 前建立加密連線並驗證憑證。`send()` 和 `receive()` 都會選用這條已包裝的連線。收到回應後，`read_response()` 依伺服器的實際標頭判斷何時結束。`-m 5` 設的是個別 socket 操作的逾時秒數，例如一次連線或一次 `recv()`。若發生逾時，`do_request()` 回傳 `28`。 [測試說明](README-testing.md#手動驗證-https)、[connect()](socket_client.py#L31)、[收送與逾時](socket_client.py#L84)
