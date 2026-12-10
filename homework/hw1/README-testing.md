# 測試方式

## 自動測試

在 HW1 目錄執行。測試以模擬的 socket 提供指定的位元組片段，只使用 Python 標準函式庫。

```bash
python3 -B -m unittest -v
```

| 測試情況 | 應驗證的結果 |
|----------|--------------|
| 送出 `a=1`，分兩次收到 10,000 位元組的回應 | 輸出完整 10,000 位元組，讀滿後立即結束接收。 |
| 同一份 chunked 回應一次送完，或每次只收到一個位元組 | 兩種情況都還原成 `hello world\n`，讀完零長度區塊和尾端標頭後停止。 |
| `Content-Length` 或 chunked 回應提早中斷 | 解析器回報資料不完整，命令列以結束碼 18 結束，標準輸出保持空白。 |
| HEAD、204、304、HTTP/1.0 回應及 100 Continue | 正確處理「標頭後結束」、「等伺服器關閉連線」和「接著還有正式回應」三種情況。 |
| `-X GET -d 'name=金門'` | 送出 GET，保留查詢參數及請求內容，`Content-Length` 為 11。 |
| 302、307 回傳相對網址 | 302 將 POST 轉為 GET，307 保留 POST 和內容，兩次都送到正確的下一個路徑。 |
| 回應長度來源衝突、轉址到不同站點 | 回報衝突的回應長度。跨站轉址會移除認證標頭與 Cookie，除錯輸出遮蔽其值。 |
| `-H 'X-Name: 金門'`、網址含中文或空白 | 標頭以 UTF-8 送出，`-v` 正確顯示中文；路徑與查詢參數轉成 `%E9%87%91` 格式，已轉碼的部分不會再轉一次。 |

也可以單獨執行各模組，直接查看解析結果和組出的 HTTP 請求。

```bash
python3 -B url_parser.py
python3 -B http_request.py
python3 -B http_response.py
```

## 用本機伺服器驗證命令列

先在第一個終端機執行 `python3 demo_server.py`，再從第二個終端機執行以下指令。

```bash
# 302 → 200，最終輸出 hello world 並顯示各段長度 5、7、0
python3 main.py -v -L http://127.0.0.1:8000/go

# POST 傳送 3 位元組，輸出檔案應有 10000 位元組
python3 main.py -d 'a=1' -o result.bin http://127.0.0.1:8000/large
wc -c < result.bin

# 顯示 204 與 no body，標準輸出是空的
python3 main.py -v http://127.0.0.1:8000/empty
```

## 手動驗證 HTTPS

有外網時，可另外用 HTTPS 檢查 TLS（傳輸加密）及憑證驗證流程。預期 `-v` 會顯示 TLS 版本、HTTP 狀態和讀取回應的方式。

```bash
python3 main.py -v -m 5 https://httpbin.org/get
```
