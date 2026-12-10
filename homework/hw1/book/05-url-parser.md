# 第 5 章　url_parser.py：拆網址

> 檔案：[url_parser.py](../url_parser.py)（110 行）
> 角色：把一串網址拆成「連線需要的資料」和「請求需要的資料」。

---

## 5.1 網址的構造

一個完整的網址可以有這麼多部分：

```
https://alice:secret@example.com:8443/api/items?id=3&sort=asc#top
└─┬─┘   └─┬─┘ └─┬──┘ └────┬────┘ └┬─┘└───┬───┘ └─────┬─────┘ └┬┘
scheme  username password  host   port   path       query    fragment
協定     帳號    密碼     主機    連接埠  路徑      查詢參數    頁內位置
```

mycurl 需要的是：

| 部分 | 用途 |
|------|------|
| scheme | 決定要不要加密（http / https）和預設連接埠 |
| host + port | **連線**要連到哪裡 |
| path + query | 放在**請求行**，告訴伺服器要什麼 |
| username + password | Basic 認證 |
| fragment（`#` 後面） | **不需要**，它是給瀏覽器捲動頁面用的，不會送給伺服器 |

## 5.2 `URLParts`：拆好的結果（第 5～7 行）

```python
URLParts = namedtuple("URLParts", [
    "scheme", "host", "port", "path", "query", "username", "password"
])

DEFAULT_PORTS = {"http": 80, "https": 443}
```

7 個欄位對應上表。`DEFAULT_PORTS` 是一個 dict，查 `DEFAULT_PORTS["https"]` 會得到 `443`。

## 5.3 `percent_encode()`：把中文轉成網址能用的格式（第 11～16 行）

```python
URL_SAFE_CHARS = "!$&'()*+,;=:@/?%[]~"

def percent_encode(text):
    return quote(text, safe=URL_SAFE_CHARS)
```

**為什麼需要轉碼？** HTTP 的請求行只能放 ASCII 字元。如果網址是 `http://127.0.0.1:8000/金門`，路徑 `/金門` 不能直接放進 `GET /金門 HTTP/1.1`。早期版本的 mycurl 遇到這種網址會直接當掉（`UnicodeEncodeError`）。

**百分比編碼（percent-encoding）** 是網址的標準轉碼方式：

1. 先把字元轉成 UTF-8 位元組：`金` → `E9 87 91`
2. 每個位元組寫成 `%` + 兩位十六進位：`%E9%87%91`

```python
>>> percent_encode("/金門")
'/%E9%87%91%E9%96%80'
>>> percent_encode("q=金 門&x=1")
'q=%E9%87%91%20%E9%96%80&x=1'      # 空白也會轉成 %20
>>> percent_encode("/a%20b")
'/a%20b'                           # 已經轉過的不會再轉一次
```

瀏覽器也是這樣做的：你在網址列打中文，實際送出去的是 `%E9%87%91` 這種格式。伺服器收到後會自己轉回中文。

- `quote` 是 Python 標準函式庫 `urllib.parse` 提供的轉碼函式。英文字母、數字和 `-._~` 一律不轉。
- `safe=URL_SAFE_CHARS`：額外指定**不要轉**的字元。`/`、`?`、`=`、`&` 這些符號在網址裡有特殊意義（分隔路徑、參數），轉掉的話意思就變了。
- 📌 `%` 也在 safe 清單裡，所以**已經轉碼過的網址不會被轉第二次**。如果把 `%` 也轉掉，`%20` 會變成 `%2520`，伺服器就看不懂了。這很重要，因為轉址時伺服器回傳的 `Location` 通常已經是轉碼過的格式。

## 5.4 `parse()`：拆網址（第 20～57 行）

```python
def parse(url, base_url=None):
    if base_url:
        url = urljoin(base_url, url)

    parsed = urlparse(url)
```

**`urlparse`** 是 Python 標準函式庫 `urllib.parse` 提供的函式，實際拆解的工作由它完成。我們的 `parse()` 負責在它的結果上**做檢查、補預設值**。

`base_url` 參數用來處理相對網址：`parse("/new/path", base_url="http://example.com:8080/old/path")` 會先組成 `http://example.com:8080/new/path` 再拆。不過 `main.py` 沒有用到這個參數，轉址時它是自己先呼叫 `urljoin`，再把完整網址交給 `parse`。這個參數主要在模組底部的自我測試裡用到。

接著一步一步檢查：

```python
scheme = parsed.scheme.lower()
if scheme not in ("http", "https"):
    raise ValueError("Unsupported scheme '{}', only http/https allowed".format(scheme))
```

協定轉成小寫（`HTTP://` 也能用），只接受 http 和 https。`ftp://` 之類的會丟出 `ValueError`，`main.py` 抓到後印出錯誤，以結束碼 3 結束。

```python
host = parsed.hostname
if not host:
    raise ValueError("No hostname found in URL")
```

`parsed.hostname` 會自動：

- 轉成小寫（`Example.COM` → `example.com`）
- 去掉 IPv6 位址的方括號（`[::1]` → `::1`）
- 去掉帳號密碼和連接埠

`http:///path` 這種沒有主機的網址會被擋下來。

```python
if parsed.port is not None:
    port = parsed.port
else:
    port = DEFAULT_PORTS[scheme]
```

網址有寫連接埠就用它，沒寫就查預設值。📌 `parsed.port` 遇到不合法的連接埠（例如 `http://x:abc/`），會自己丟出 `ValueError: Port could not be cast to integer value as 'abc'`，同樣在 main.py 被轉成結束碼 3。

```python
path = percent_encode(parsed.path) if parsed.path else "/"
query = percent_encode(parsed.query)
```

`http://example.com` 沒有路徑，HTTP 請求行不能空著，所以補上 `/`（網站根目錄）。

路徑和查詢參數都會經過 `percent_encode()`（5.3 節），中文和空白會被轉成 `%XX` 格式。

`query` 不含 `?` 本身，例如 `from=demo`。fragment（`#section`）在這裡被**丟掉**，不放進 URLParts。

```python
username = parsed.username
password = parsed.password
return URLParts(scheme=scheme, host=host, port=port, path=path,
                query=query, username=username, password=password)
```

## 5.5 實際例子

模組底部附了自我測試，直接執行就能看到結果：

```bash
python3 url_parser.py
```

```text
OK:   parse('http://example.com') -> URLParts(scheme='http', host='example.com', port=80, path='/', query='', username=None, password=None)
OK:   parse('https://example.com:8443/path') -> URLParts(scheme='https', host='example.com', port=8443, path='/path', query='', username=None, password=None)
OK:   parse('http://user:pass@example.com/q?q=1#frag') -> URLParts(scheme='http', host='example.com', port=80, path='/q', query='q=1', username='user', password='pass')
OK:   parse('http://example.com') -> URLParts(scheme='http', host='example.com', port=80, path='/', query='', username=None, password=None)
OK:   parse('/new/path') -> URLParts(scheme='http', host='example.com', port=8080, path='/new/path', query='', username=None, password=None)
OK:   parse('http://example.com/金門?q=金 門&a=%20') -> URLParts(scheme='http', host='example.com', port=80, path='/%E9%87%91%E9%96%80', query='q=%E9%87%91%20%E9%96%80&a=%20', username=None, password=None)

All tests passed.
```

第三個例子可以看到：帳號密碼被拆出來，`q=1` 是 query，`#frag` 不見了。

最後一個例子可以看到：中文和空白被轉碼，原本就是 `%20` 的部分維持不變。

## 5.6 `format_host()`：產生 Host 標頭的值（第 60～68 行）

```python
def format_host(url_parts):
    host = url_parts.host
    if ":" in host:
        host = f"[{host}]"
    if url_parts.port != DEFAULT_PORTS[url_parts.scheme]:
        host = f"{host}:{url_parts.port}"
    return host
```

| 輸入 | 輸出 | 原因 |
|------|------|------|
| `http`, `example.com`, 80 | `example.com` | 80 是 http 預設值，省略 |
| `http`, `127.0.0.1`, 8000 | `127.0.0.1:8000` | 非預設，加上連接埠 |
| `https`, `example.com`, 443 | `example.com` | 443 是 https 預設值 |
| `http`, `::1`, 8080 | `[::1]:8080` | IPv6 位址本身有冒號，要用方括號包起來 |

**為什麼 IPv6 要加方括號？** IPv6 位址長得像 `2001:db8::1`，裡面就有冒號。如果寫成 `2001:db8::1:8080`，沒人分得出最後的 `8080` 是位址的一部分還是連接埠。加上方括號寫成 `[2001:db8::1]:8080` 就清楚了。程式用「主機名稱裡有沒有冒號」來判斷是不是 IPv6，因為一般網域名稱和 IPv4 位址都不會有冒號。

這個函式被 `http_request.py` 用來產生 `Host:` 標頭，也被下面的 `build_url` 使用。

## 5.7 `build_url()`：組回網址（第 71～76 行）

```python
def build_url(url_parts):
    path = url_parts.path
    if url_parts.query:
        path = f"{path}?{url_parts.query}"
    return f"{url_parts.scheme}://{format_host(url_parts)}{path}"
```

`parse` 的反向操作，把 URLParts 組回網址字串，只用在 `-v` 的除錯輸出（`* Target: ...`、`* Redirect ...`）。

📌 組回來的網址**不含帳號密碼**，也**不含 fragment**。這是刻意的：除錯訊息不應該把密碼印到螢幕上。所以你輸入 `'http://127.0.0.1:8000/echo?from=demo#section'`，會看到：

```text
* Target: http://127.0.0.1:8000/echo?from=demo
```

網址有中文時，顯示的是轉碼後的樣子，也就是實際送出去的路徑：

```text
$ python3 main.py -v 'http://127.0.0.1:8000/金門?q=金 門'
* Target: http://127.0.0.1:8000/%E9%87%91%E9%96%80?q=%E9%87%91%20%E9%96%80
> GET /%E9%87%91%E9%96%80?q=%E9%87%91%20%E9%96%80 HTTP/1.1
```

## 5.8 本章小結

- `percent_encode()`：中文、空白 → `%XX`，已轉碼的部分和有特殊意義的符號不動。
- `parse()`：網址 → `URLParts`。檢查協定和主機，補上預設連接埠和 `/`，路徑和查詢參數轉碼，丟掉 fragment。
- `format_host()`：產生 `Host` 標頭的值，預設連接埠省略，IPv6 加方括號。
- `build_url()`：URLParts → 不含密碼的網址字串，給除錯訊息用。
- 任何網址問題都以 `ValueError` 回報，main.py 轉成結束碼 3。

### 自我檢查

1. `parse("HTTPS://Example.com")` 的 port 和 path 各是什麼？
2. `format_host` 收到 `https`、`example.com`、`80` 會回傳什麼？
3. 為什麼 `%` 要放在 `URL_SAFE_CHARS` 裡？

<details><summary>答案</summary>

1. port = 443，path = `/`（scheme 和 host 也都會變成小寫）。
2. `example.com:80`。對 https 來說，80 不是預設連接埠，所以要寫出來。
3. 避免已經轉碼過的網址被轉第二次。例如 `%20` 如果再轉，`%` 會變成 `%25`，結果變成 `%2520`，伺服器就認不出來了。

</details>

下一章：[第 6 章　http_request.py](06-http-request.md)
