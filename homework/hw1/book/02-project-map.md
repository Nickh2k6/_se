# 第 2 章　專案地圖

> 先看森林再看樹。這一章說明 HW1 有哪些檔案、每個檔案負責什麼、它們怎麼互相合作。

---

## 2.1 檔案清單

```
homework/hw1/
├── main.py             ← 總指揮：讀參數、串起整個流程、輸出結果（257 行）
├── url_parser.py       ← 拆網址（110 行）
├── http_request.py     ← 組出要送出的 HTTP 請求（84 行）
├── socket_client.py    ← 建立連線、送出、接收（161 行）
├── http_response.py    ← 把收到的位元組解析成回應（267 行）
├── utils.py            ← -v 除錯訊息的小工具（52 行）
├── demo_server.py      ← 練習用的本機伺服器（74 行）
├── test_mycurl.py      ← 自動測試（200 行）
├── README.md           ← 作業說明
├── README-testing.md   ← 測試說明
├── __pycache__/        ← Python 自動產生的快取，不用管
└── book/               ← 你正在讀的這本書
```

`__pycache__` 是 Python 執行時自動產生的資料夾，裡面是把 `.py` 先翻譯好的 `.pyc` 檔，下次執行比較快。它不是作業的一部分，刪掉也會再自動產生。

## 2.2 用「寄信」來比喻

把 mycurl 想成一間郵局，每個檔案是一個部門：

| 檔案 | 部門 | 做的事 |
|------|------|--------|
| `main.py` | 櫃檯主管 | 聽客人（你）交代要寄什麼、寄去哪，分派工作給各部門，最後把回信交給客人 |
| `url_parser.py` | 地址分析員 | 把「`http://127.0.0.1:8000/go`」拆成「哪棟樓、幾號門、收件人是誰」 |
| `http_request.py` | 寫信員 | 照 HTTP 規定的格式把信寫好 |
| `socket_client.py` | 郵差 | 跑到對方家門口、把信塞進去、站在門口等回信 |
| `http_response.py` | 拆信員 | 回信是一張一張碎紙條送來的，他負責拼好，看出狀態碼、標頭和內容 |
| `utils.py` | 工作日誌 | 開了 `-v` 時，把每一步記下來給你看 |
| `demo_server.py` | 練習用的收信人 | 在你自己電腦上，專門回固定內容的對象 |
| `test_mycurl.py` | 品管 | 用假郵差、假回信檢查每個部門有沒有出錯 |

## 2.3 誰 import 誰

`import` 就是「我要用你的東西」。可以把模組想成上下分層，**上層使用下層**，下層不會反過來用上層：

```
第 1 層（總指揮）  main.py                     ← 下面每一個模組都直接用到
                      │
第 2 層（流程）    http_request.py     socket_client.py
                      │                   │
                      ▼                   ▼
第 3 層（基礎）    url_parser.py       http_response.py
                                          │
                                          ▼
第 4 層（工具）                        utils.py   ← socket_client 也直接用它

另外：demo_server.py 是獨立程式，不 import 任何作業檔案
      test_mycurl.py import 了 main 和 http_response
```

詳細列表：

| 檔案 | import 了誰 | 拿來做什麼 |
|------|-------------|-----------|
| `main.py` | `url_parser` | `parse`（拆網址）、`build_url`（除錯時把網址組回來顯示） |
| | `http_request` | `build`（組請求）、`build_basic_auth_header`（帳號密碼標頭） |
| | `http_response` | 例外類別、`is_redirect`、`get_redirect_url` |
| | `socket_client` | `Connection` 類別和連線相關的例外 |
| | `utils` | 除錯輸出函式 |
| `http_request.py` | `url_parser` | `format_host`（產生 `Host` 標頭的值） |
| `socket_client.py` | `http_response` | `read_response`（把收到的位元組交給它解析） |
| | `utils` | `debug_print` |
| `http_response.py` | `utils` | `debug_print`、`debug_http_head` |
| `utils.py` | （只有 `sys`） | |

📌 注意 `socket_client` 用了 `http_response`，反過來則沒有。**解析器（`http_response`）完全不知道 socket 的存在**，它只要求呼叫者給它一個「每次呼叫就吐出一段位元組」的函式。這個設計讓測試可以拿假資料餵給解析器，不需要真的連網路（第 8、11 章會再提）。

## 2.4 兩個重要的資料盒子

模組之間傳遞資料，主要靠兩個 `namedtuple`：

### `URLParts`（定義在 [url_parser.py:5](../url_parser.py#L5)）

拆好的網址，有 7 個欄位：

```python
URLParts(scheme='http', host='127.0.0.1', port=8000, path='/echo',
         query='from=demo', username=None, password=None)
```

### `Response`（定義在 [http_response.py:8](../http_response.py#L8)）

解析好的回應，有 5 個欄位：

```python
Response(status_code=200, reason='OK',
         headers={'content-length': '29', ...},
         body=b'method=POST\ndata=...',
         raw_head=b'HTTP/1.1 200 OK\r\n...')
```

**`namedtuple` 是什麼？** 就是「每一格都有名字的 tuple」。普通 tuple 要用 `t[1]` 取第二格，namedtuple 可以寫 `t.host`，比較好讀。它跟 tuple 一樣**建立後就不能修改**。

```python
from collections import namedtuple
Point = namedtuple("Point", ["x", "y"])
p = Point(3, 4)
p.x      # 3
p[0]     # 也是 3
```

## 2.5 整體流程一張圖

```
你打的指令
   │
   ▼
main.py  parse_args()          把 sys.argv 整理成 args 物件
   │
   ▼
main.py  main()                決定方法（GET/POST）、讀 -d 內容、處理 --user
   │
   ▼  對每一個網址：
url_parser.parse()             網址 → URLParts
   │
   ▼
main.py  do_request()  ◀──────────────────────────┐
   │                                              │
   ├─ http_request.build()     URLParts → 請求位元組  │
   ├─ Connection.connect()     DNS 查詢 + TCP 連線    │
   ├─ Connection.send()        送出請求              │
   ├─ Connection.receive()                         │
   │     └─ http_response.read_response()          │
   │           位元組碎片 → Response                │
   ├─ Connection.close()       掛斷                 │
   │                                              │
   ├─ 是轉址而且有 -L？ ── 是 ── 算出下一個網址 ─────────┘
   │
   └─ 否 → 把 body 寫到螢幕或 -o 指定的檔案
   │
   ▼
sys.exit(結束碼)
```

第 3 章會拿一行實際的指令，沿著這張圖一步一步走一遍。

## 2.6 程式裡會遇到的 Python 語法

HW1 用到一些課堂上可能還沒教的寫法。先在這裡集中說明，讀程式時就不會卡住。

### `if __name__ == "__main__":`

每個 `.py` 檔都有一個內建變數 `__name__`：

- **直接執行**這個檔案（`python3 main.py`）時，`__name__` 是 `"__main__"`
- **被別人 import** 時，`__name__` 是模組名稱（例如 `"main"`）

所以這行的意思是「只有直接執行我的時候，才跑底下的程式」。HW1 的每個模組底部都有一段，直接執行就會跑小測試：

```bash
python3 url_parser.py      # 跑 url_parser 自帶的測試
```

但 `main.py` import `url_parser` 時，那段測試**不會**執行。

### import 時發生什麼事

`import url_parser` 時，Python 會**從頭到尾執行一次** `url_parser.py`：定義常數、定義函式、定義類別。只是「定義」，函式本體還不會跑，要等有人呼叫才會執行。

### `class` 與例外繼承

```python
class ResponseError(ValueError):
    pass

class IncompleteResponseError(ResponseError):
    pass
```

這是在**自己定義錯誤種類**。括號裡的是「父類別」，`IncompleteResponseError` 是一種 `ResponseError`，`ResponseError` 又是一種 `ValueError`。好處是可以分層處理：

```python
try:
    ...
except IncompleteResponseError:   # 只抓「回應不完整」
    ...
except ResponseError:             # 抓其他所有「回應格式錯誤」
    ...
```

📌 **順序很重要**：Python 由上往下比對 `except`，遇到第一個符合的就進去。子類別一定要寫在父類別**前面**，否則子類別的錯誤會先被父類別那一行攔走，永遠輪不到子類別那一行。

### `raise ... from ...`

```python
except socket.timeout as error:
    raise TimeoutError("Send timed out") from error
```

意思是「抓到 A 錯誤，改丟出 B 錯誤，並註明 B 是因為 A 造成的」。把底層的錯誤翻譯成自己模組的錯誤，呼叫者就不用知道 socket 的細節。

### `try / except / finally`

```python
try:
    做事
except 某錯誤:
    return 7
finally:
    conn.close()   # 不管成功、失敗、還是 return，最後一定會執行
```

📌 就算 `except` 裡面寫了 `return`，`finally` 還是**會先執行完**才真正 return。mycurl 用這個特性確保連線一定會被關掉。

### `with` 敘述

```python
with open(filepath, "rb") as f:
    data = f.read()
# 離開 with 區塊時，檔案自動關閉
```

`with` 保證區塊結束時自動做收尾（關檔案、關連線）。`"rb"` 是「讀取（read）+ 二進位（binary）」模式，讀出來的是 `bytes`。

### 函式也可以當參數傳（callback）

```python
def read_chunk():
    return sock.recv(8192)

read_response(read_chunk, ...)   # 把「函式本身」傳進去，注意沒有加括號
```

`read_response` 拿到這個函式後，需要資料時就呼叫 `read_chunk()`。這種「把函式交給別人，讓別人在適當時機呼叫」的寫法叫做 **callback（回呼函式）**。HW1 的 `read_chunk` 和進度條 `on_progress` 都是 callback。

### 內層函式記得外層變數（closure）

```python
def receive(self, ...):
    sock = self._ssl_sock or self._sock
    def read_chunk():
        return sock.recv(RECV_BUF_SIZE)   # 用到外層的 sock
    return read_response(read_chunk, ...)
```

`read_chunk` 定義在 `receive` 裡面，它「記得」外層的 `sock`。就算交給別的函式呼叫，它仍然知道要從哪個 socket 讀。這叫 **closure（閉包）**。

### `lambda`

```python
lambda: source.read(8192)
```

這是「沒有名字的一行函式」，等同於：

```python
def 匿名():
    return source.read(8192)
```

### `:=`（海象運算子）

```python
while (line := reader.read_line()):
    lines.append(line)
```

意思是「先把 `reader.read_line()` 的結果存進 `line`，再拿 `line` 判斷要不要繼續迴圈」。等同於：

```python
while True:
    line = reader.read_line()
    if not line:       # 空的 b"" 被當成 False
        break
    lines.append(line)
```

### `x or y`

```python
sock = self._ssl_sock or self._sock
```

如果 `self._ssl_sock` 有值（不是 `None`），就用它，否則用 `self._sock`。也就是「有加密的 socket 就用加密的，沒有就用普通的」。

### f-string

```python
f"* Target: {url}"
```

字串前面加 `f`，`{}` 裡的變數會被代換成它的值。HW1 也有舊式寫法 `"Error: {}".format(e)`，效果一樣。

### `global`

```python
VERBOSE = False

def set_verbose(enabled):
    global VERBOSE
    VERBOSE = enabled
```

在函式裡想**修改**模組層級的變數，必須先宣告 `global`。否則 Python 會以為你要建立一個新的區域變數。

---

## 本章小結

- 6 個主要模組各管一件事：**拆網址 → 組請求 → 連線收送 → 解析回應**，由 `main.py` 串起來。
- 模組之間用 `URLParts` 和 `Response` 兩個 namedtuple 傳資料。
- 解析器不直接碰 socket，只吃一個「給我下一段位元組」的函式，所以很好測試。

下一章：[第 3 章　一行指令的旅程](03-journey.md)
