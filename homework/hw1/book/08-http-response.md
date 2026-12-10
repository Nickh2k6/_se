# 第 8 章　http_response.py：讀回應

> 檔案：[http_response.py](../http_response.py)（267 行）
> 角色：從一批一批送來的位元組裡，拼出完整的 HTTP 回應：狀態碼、標頭、內容。並且判斷**什麼時候該停止讀取**。
>
> 這是整個作業最難、也最核心的部分。慢慢讀。

---

## 8.1 要解決的問題

第 7 章說過，`recv()` 每次給多少資料是不固定的。同一份回應：

```
HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello
```

可能一次全部收到，也可能被切成這樣：

```
第 1 次 recv()：HTTP/1.1 200 OK\r\nContent-Len
第 2 次 recv()：gth: 5\r\n\r\nhe
第 3 次 recv()：llo
```

甚至一次只收到 1 個位元組。解析器必須做到：

1. **不管怎麼切，都拼回正確的結果**
2. **讀到剛好結束的地方就停**，不多讀，也不少讀
3. **資料不完整時要發現**，而不是把殘缺的資料當成正常結果

## 8.2 資料結構（第 8～20 行）

```python
Response = namedtuple("Response", [
    "status_code", "reason", "headers", "body", "raw_head"
])

REDIRECT_STATUS_CODES = frozenset({301, 302, 303, 307, 308})

class ResponseError(ValueError): pass
class IncompleteResponseError(ResponseError): pass
```

| 欄位 | 型別 | 例子 |
|------|------|------|
| `status_code` | int | `200` |
| `reason` | str | `"OK"` |
| `headers` | dict（key 一律小寫） | `{"content-length": "5"}` |
| `body` | bytes | `b"hello"` |
| `raw_head` | bytes | 原始的狀態行 + 標頭，給除錯用 |

- `frozenset`：不能修改的 set（集合）。用 set 是因為「某個值在不在裡面」的查詢很快；用 frozen 是因為這份清單不應該被改動。
- 兩種錯誤：
  - `ResponseError`：**格式錯誤**，伺服器送來的東西不符合 HTTP 規則 → 結束碼 56
  - `IncompleteResponseError`：**資料不完整**，還沒讀完連線就斷了 → 結束碼 18

## 8.3 `_ResponseReader`：緩衝區（第 24～82 行）

**緩衝區（buffer）** 是一塊暫存區，用來放「已經收到、但還沒處理」的位元組。

```python
class _ResponseReader:
    def __init__(self, read_chunk):
        self.read_chunk = read_chunk      # 「給我下一批資料」的函式
        self.buffer = bytearray()          # 暫存區，一開始是空的
```

用 `bytearray` 而不是 `bytes`，因為要不斷在**後面追加**新資料、在**前面刪掉**已處理的資料，`bytearray` 可以直接修改。

類別名稱開頭的 `_` 代表這是模組內部使用的，外面不應該直接用。

它提供四個方法：

| 方法 | 做什麼 |
|------|--------|
| `read_line()` | 取出一整行（到 `\r\n` 為止） |
| `read_up_to(size)` | 取出最多 size 個位元組 |
| `copy_body(...)` | 讀固定長度（或讀到連線結束）的內容 |
| `read_chunk_ending()` | 讀掉並檢查分段後面的 `\r\n` |

### 8.3.1 `read_line()`：讀一行（第 29～43 行）

```python
def read_line(self):
    search_from = 0
    while True:
        line_end = self.buffer.find(b"\r\n", search_from)
        if line_end >= 0:
            line = bytes(self.buffer[:line_end])
            del self.buffer[:line_end + 2]
            return line
        search_from = max(0, len(self.buffer) - 1)
        chunk = self.read_chunk()
        if not chunk:
            raise IncompleteResponseError("Response ended before the next CRLF")
        self.buffer.extend(chunk)
```

邏輯：

1. 在緩衝區裡找 `\r\n`
2. **找到了**：取出它前面的內容當作這一行（不含 `\r\n`），然後把「這一行 + `\r\n`」從緩衝區刪掉，回傳
3. **沒找到**：再讀一批資料，接到緩衝區後面，回到步驟 1
4. 讀到 `b""`（連線結束了），但還沒找到行尾 → 資料不完整

`find` 找不到時回傳 `-1`，所以用 `>= 0` 判斷有沒有找到。

**用例子走一遍。** 假設資料這樣切：`HTTP/1.1 200 OK\r\nContent-Len`、`gth: 5\r\n\r\nhello`。

```
【第 1 次呼叫 read_line()】
buffer = (空)
  找 \r\n → 沒有 → read_chunk() 拿到 "HTTP/1.1 200 OK\r\nContent-Len"
buffer = "HTTP/1.1 200 OK\r\nContent-Len"
  找 \r\n → 在位置 15
  取出 "HTTP/1.1 200 OK"，刪掉前 17 個位元組
buffer = "Content-Len"
回傳 b"HTTP/1.1 200 OK"

【第 2 次呼叫 read_line()】
buffer = "Content-Len"
  找 \r\n → 沒有 → read_chunk() 拿到 "gth: 5\r\n\r\nhello"
buffer = "Content-Length: 5\r\n\r\nhello"
  找 \r\n → 找到
  取出 "Content-Length: 5"
buffer = "\r\nhello"
回傳 b"Content-Length: 5"

【第 3 次呼叫 read_line()】
buffer = "\r\nhello"
  找 \r\n → 在位置 0
  取出 ""（空行！代表標頭結束）
buffer = "hello"               ← 內容留在緩衝區，等著被讀
回傳 b""
```

📌 **重點**：多讀進來的資料（例如 `hello`）**不會被丟掉**，而是留在緩衝區，給下一個步驟使用。這就是緩衝區存在的意義。

**`search_from` 的小優化：** 沒找到 `\r\n` 時，下一輪不需要從頭重找，只要從「舊資料的最後一個位元組」開始找。為什麼是最後一個而不是最後之後？因為 `\r` 和 `\n` 可能剛好被切開：舊資料最後是 `\r`，新資料開頭是 `\n`。從 `\r` 那個位置開始找，才不會漏掉。

### 8.3.2 `read_up_to(size)`：取最多 size 個位元組（第 45～53 行）

```python
def read_up_to(self, size):
    if not self.buffer:
        self.buffer.extend(self.read_chunk())
    if size is None:
        size = len(self.buffer)
    chunk = bytes(self.buffer[:size])
    del self.buffer[:size]
    return chunk
```

- 緩衝區空了才去讀一批新的。
- `size is None` 代表「有多少拿多少」。
- `self.buffer[:size]`：切片在資料不夠時不會出錯，只會給你現有的部分。所以回傳的可能**少於** size。
- 如果緩衝區是空的，而且 `read_chunk()` 回傳 `b""`（連線結束），這個函式就會回傳 `b""`。呼叫它的人要負責判斷這代表什麼。

### 8.3.3 `copy_body()`：讀內容（第 55～72 行）

```python
def copy_body(self, body, length, on_progress, total=None):
    remaining = length
    while remaining != 0:
        chunk = self.read_up_to(remaining)
        if not chunk:
            if remaining is not None:
                raise IncompleteResponseError(
                    f"Response body ended with {remaining} bytes left to read")
            break
        body.extend(chunk)
        if remaining is not None:
            remaining -= len(chunk)
        if on_progress:
            on_progress(len(body), total)
```

兩種模式：

| `length` | 意思 | 什麼時候停 | 收到 `b""` 時 |
|----------|------|-----------|--------------|
| 一個數字 | 要讀剛好這麼多位元組 | `remaining` 變成 0 | **錯誤**：說好的數量還沒讀滿 |
| `None` | 長度未知 | 收到 `b""` | **正常結束** |

📌 `while remaining != 0` 這個條件同時適用兩種模式：`None != 0` 永遠是 `True`，所以長度未知時，迴圈只能靠 `break` 離開。

- `body` 是呼叫者傳進來的 `bytearray`，讀到的資料直接接在它後面。這樣 chunked 模式可以多次呼叫 `copy_body`，把每一段都接進同一個 body。
- `on_progress(len(body), total)`：每讀到一批就呼叫進度條 callback，傳入「目前總共收到多少」。

**資料不完整的實際例子**（說好 5 個位元組，只收到 `he` 就斷線）：

```text
Error: Response body ended with 3 bytes left to read
```

結束碼 18。

### 8.3.4 `read_chunk_ending()`：讀分段的結尾（第 74～82 行）

```python
def read_chunk_ending(self):
    ending = self.read_up_to(2)
    if len(ending) == 1:
        ending += self.read_up_to(1)
    if len(ending) < 2:
        raise IncompleteResponseError("Response ended before the chunk CRLF")
    if ending != b"\r\n":
        raise ResponseError("Missing CRLF after chunk data")
```

chunked 格式中，每一段內容的後面都**必須**接一個 `\r\n`。這個函式讀 2 個位元組並檢查它是不是 `\r\n`。

為什麼要寫 `if len(ending) == 1`？因為 `read_up_to(2)` 可能只拿到 1 個位元組：緩衝區剛好只剩 `\r`，`\n` 在下一批資料裡。這時候要再讀 1 個補上。

- 讀不到 2 個位元組 → 不完整（18）
- 讀到了但不是 `\r\n` → 格式錯誤（56）。例如伺服器說這段有 2 個位元組，實際卻送了 3 個：`2\r\nhe!\r\n`，讀完 `he` 之後接著的是 `!\r`，不是 `\r\n`。

## 8.4 `read_response()`：主流程（第 91～130 行）

這是 socket_client 呼叫的入口函式。

### 8.4.1 讀狀態行和標頭

```python
def read_response(read_chunk, method="GET", on_progress=None):
    reader = _ResponseReader(read_chunk)

    while True:
        lines = [reader.read_line()]
        while (line := reader.read_line()):
            lines.append(line)
        status_code, reason, headers = _parse_head(lines)
        raw_head = b"\r\n".join(lines)
        debug_http_head("<", raw_head)
        if not 100 <= status_code < 200 or status_code == 101:
            break
        debug_print(f"* Interim response: {status_code}")
```

1. 第一行一定是狀態行，先讀進來。
2. `while (line := reader.read_line()):` 一直讀，直到讀到空行 `b""`（空的 bytes 在條件判斷中視為 `False`）。每一行標頭都放進 `lines`。
3. 交給 `_parse_head()` 解析。
4. `b"\r\n".join(lines)` 把各行重新接起來，存成 `raw_head` 給除錯用。

**外層的 `while True` 是為了 1xx 中間回應。** 有時伺服器會先送一個 `100 Continue`（「我收到了，繼續」），然後**同一條連線上**才送真正的回應：

```
HTTP/1.1 100 Continue\r\n
\r\n
HTTP/1.1 200 OK\r\n          ← 這才是正式回應
Content-Length: 2\r\n
\r\n
OK
```

所以讀到 1xx 狀態碼時，丟掉它，回到迴圈開頭再讀一次。

`not 100 <= status_code < 200 or status_code == 101` 的意思是「**不是 1xx，或者是 101**」就跳出迴圈。`101 Switching Protocols` 比較特別，意思是「接下來改用別的協定溝通」（例如 WebSocket），之後就不是 HTTP 了，所以把它當成最終回應，讀完標頭就停。

Python 支援 `100 <= x < 200` 這種連續比較的寫法，意思是 `100 <= x and x < 200`。

### 8.4.2 決定內容怎麼讀（Body framing）

這是整個解析器最關鍵的判斷。按照**優先順序**由上往下檢查：

```python
body = bytearray()
if method.upper() == "HEAD" or status_code in (101, 204, 304):
    debug_print("* Body framing: no body")
elif "transfer-encoding" in headers:
    if "content-length" in headers:
        raise ResponseError("Response has both Transfer-Encoding and Content-Length")
    if headers["transfer-encoding"].lower() != "chunked":
        raise ResponseError("Unsupported Transfer-Encoding")
    debug_print("* Body framing: Transfer-Encoding: chunked")
    _read_chunked(reader, body, on_progress)
elif "content-length" in headers:
    length = _content_length(headers["content-length"])
    debug_print(f"* Body framing: Content-Length: {length}")
    reader.copy_body(body, length, on_progress, total=length)
else:
    debug_print("* Body framing: connection close")
    reader.copy_body(body, None, on_progress)
```

畫成流程圖：

```
            是 HEAD 請求？或狀態碼 101/204/304？
               │是                        │否
               ▼                          ▼
           沒有內容              有 Transfer-Encoding？
           （讀完標頭就停）          │是                    │否
                              ▼                      ▼
                  同時有 Content-Length？      有 Content-Length？
                     │是         │否            │是            │否
                     ▼           ▼              ▼              ▼
                 格式錯誤   是 chunked？    讀剛好 N 個    讀到連線關閉
                  （56）      │是  │否       位元組
                              ▼    ▼
                       分段讀取  不支援（56）
```

**為什麼 HEAD 要特別處理？** HEAD 的意思是「只要標頭」。但伺服器仍然可能在標頭裡寫 `Content-Length: 10000`，告訴你「如果用 GET，內容會有 10000 位元組」。這時如果照著 Content-Length 去讀，就會一直等一份永遠不會來的內容。實際執行：

```text
> HEAD /large HTTP/1.1
...
< Content-Length: 10000
<
* Body framing: no body
* Response body: 0 bytes
```

**204 / 304** 在 HTTP 規格中也規定不能有內容。

**為什麼兩個長度標頭同時出現是錯誤？** 如果兩個標頭說法不一致，就沒辦法確定內容到底在哪裡結束。有心人可以利用這種不一致來攻擊（叫做 HTTP request smuggling），所以乾脆當成錯誤拒絕。

**`Transfer-Encoding` 只接受 `chunked`**：像 `gzip, chunked` 這種多層編碼，這個作業沒有實作，回報「不支援」。

### 8.4.3 組成結果

```python
debug_print(f"* Response body: {len(body)} bytes")
return Response(status_code, reason, headers, bytes(body), raw_head)
```

`bytes(body)` 把可修改的 `bytearray` 轉成不可修改的 `bytes` 再放進 Response。

## 8.5 `_parse_head()`：解析狀態行和標頭（第 133～155 行）

### 狀態行

```python
status_line = lines[0].decode("latin-1")
parts = status_line.split(" ", 2)
if len(parts) < 2 or not re.fullmatch(r"HTTP/1\.[01]", parts[0]):
    raise ResponseError(f"Malformed status line: {status_line}")
if not re.fullmatch(r"[1-5][0-9]{2}", parts[1]):
    raise ResponseError(f"Invalid status code: {parts[1]}")
status_code = int(parts[1])
reason = parts[2] if len(parts) == 3 else ""
```

- `decode("latin-1")`：位元組轉字串。Latin-1 的特性是**任何位元組都能解碼**，不會因為伺服器送來奇怪的字元而出錯。
- `split(" ", 2)`：最多切兩次。`"HTTP/1.1 404 Not Found"` → `["HTTP/1.1", "404", "Not Found"]`，說明文字裡的空白會保留。
- **正規表示式（regular expression，regex）** 是描述「字串長什麼樣」的規則語言：
  - `r"HTTP/1\.[01]"`：`HTTP/1.` 後面接 `0` 或 `1`。`\.` 代表真正的句點（單獨的 `.` 在 regex 裡代表「任意字元」）。
  - `r"[1-5][0-9]{2}"`：第一位數是 1～5，後面接兩個 0～9 的數字，也就是 100～599。
  - `re.fullmatch`：**整個**字串都要符合規則，多一個字元都不行。
- 說明文字（reason）可以省略，例如 `HTTP/1.1 200` 也算合法，這時 reason 是空字串。

### 標頭

```python
headers = {}
for line in lines[1:]:
    key, separator, value = line.decode("latin-1").partition(":")
    if not separator:
        raise ResponseError("Malformed response header")
    name = key.strip().lower()
    if name in ("content-length", "transfer-encoding") and name in headers:
        headers[name] += ", " + value.strip()
    else:
        headers[name] = value.strip()
return status_code, reason, headers
```

- `partition(":")`：在**第一個**冒號切成三份：`(前面, ":", 後面)`。找不到冒號時，中間那份是空字串，代表格式錯誤。
  - `"Location: http://x/"` → `("Location", ":", " http://x/")`，網址裡的冒號會被保留在值裡。
- `.lower()`：📌 HTTP 標頭名稱**不分大小寫**，`Content-Length`、`content-length`、`CONTENT-LENGTH` 都是同一個。全部轉成小寫存放，之後查詢只要用小寫就好。
- **重複的長度標頭會合併**：如果伺服器送了兩個 `Content-Length`，不會只留最後一個，而是合併成 `"1, 2"`，交給 `_content_length` 檢查是否矛盾。其他重複的標頭（例如多個 `Set-Cookie`）則是**後面的覆蓋前面的**。

## 8.6 `_content_length()`：檢查長度值（第 158～169 行）

```python
def _content_length(value):
    lengths = [part.strip() for part in value.split(",")]
    if any(not re.fullmatch(r"[0-9]+", length) for length in lengths):
        raise ResponseError("Invalid Content-Length")
    try:
        sizes = {int(length) for length in lengths}
    except ValueError as error:
        raise ResponseError("Invalid Content-Length") from error
    if len(sizes) != 1:
        raise ResponseError("Conflicting Content-Length values")
    return sizes.pop()
```

| 輸入 | 結果 |
|------|------|
| `"5"` | `5` |
| `"5, 5"` | `5`（重複但一致，可以接受） |
| `"1, 2"` | 錯誤：數值互相矛盾 |
| `"-1"` 或 `"abc"` | 錯誤：不是純數字 |

- `any(...)`：只要有任何一個不符合就是 `True`。
- `{int(x) for x in ...}`：**集合推導式**，產生一個 set。set 會自動去除重複，所以 `"5, 5"` 會變成 `{5}`，只有一個元素，代表一致。`"5, 05"` 也會變成 `{5}`。
- `sizes.pop()`：從 set 取出唯一的那個值。

## 8.7 `_read_chunked()`：讀分段內容（第 172～188 行）

```python
def _read_chunked(reader, body, on_progress):
    while True:
        size_field = reader.read_line().split(b";", 1)[0].strip()
        if not re.fullmatch(rb"[0-9a-fA-F]+", size_field):
            raise ResponseError("Invalid chunk size")
        size = int(size_field, 16)
        debug_print(f"* Chunk size: {size} bytes")
        if size == 0:
            while reader.read_line():
                pass
            return
        reader.copy_body(body, size, on_progress)
        reader.read_chunk_ending()
```

chunked 格式：

```
5\r\n             ← 長度（十六進位）
hello\r\n         ← 內容 + 行尾
7\r\n
 world\n\r\n      ← 內容是 " world\n"（7 個位元組），後面才是行尾
0\r\n             ← 長度 0 = 結束
\r\n              ← 最後的空行
```

每一圈做的事：

1. **讀長度行**。`split(b";", 1)[0]`：長度後面可以接分號和額外資訊（叫做 chunk extension，例如 `5;demo=yes`），我們只要分號前面的部分。
2. **檢查是十六進位數字**。`rb"..."` 是「原始 + 位元組」版本的 regex，因為 `size_field` 是 bytes。
3. **轉成整數**：`int(b"a", 16)` = 10，`int(b"1F", 16)` = 31。第二個參數 16 代表十六進位。
4. **長度是 0**：結束。0 後面可能還有**尾端標頭（trailer）**，例如 `X-Demo: end`，一直讀到空行為止，內容直接丟掉不用。
5. **否則**：用 `copy_body` 讀剛好 `size` 個位元組接進 body，再用 `read_chunk_ending` 確認後面是 `\r\n`。

📌 `copy_body` 在這裡呼叫時**沒有傳 `total`**，因為 chunked 模式事先不知道總長度，所以進度條會顯示「Received N bytes」，而不是百分比。

📌 **長度數字和 `\r\n` 只是傳輸用的標記**，不會放進 body。最後 body 只有 `hello world\n`。

## 8.8 `parse()`：處理現成的位元組（第 85～88 行）

```python
def parse(raw_bytes, method="GET"):
    source = BytesIO(raw_bytes)
    return read_response(lambda: source.read(8192), method)
```

如果手上已經有一整份回應的位元組（不是從網路來的），可以用這個函式解析。

`BytesIO` 把一段 bytes 包裝成「像檔案一樣可以一次讀一點」的物件。`source.read(8192)` 每次讀最多 8192 個位元組，讀完了就回傳 `b""`，行為跟 socket 的 `recv()` **一模一樣**。所以 `read_response` 根本分不出資料是從網路來的還是從記憶體來的。

這就是 7.5 節說的設計好處：**同一個解析器，可以接不同的資料來源**。

## 8.9 轉址的小工具（第 191～196 行）

```python
def is_redirect(response):
    return response.status_code in REDIRECT_STATUS_CODES

def get_redirect_url(response):
    return response.headers.get("location")
```

- `is_redirect`：狀態碼是不是 301/302/303/307/308。
- `get_redirect_url`：取出 `location` 標頭（小寫，因為存放時已經轉成小寫）。`dict.get()` 找不到時回傳 `None`，不會出錯。

## 8.10 自我測試（第 199～267 行）

```bash
python3 http_response.py
```

```text
=== Test 1: Simple response ===
Status: 200 OK
Headers: {'content-type': 'text/plain', 'content-length': '5'}
Body: b'hello'
PASS

=== Test 2: Chunked response ===
Status: 200
Body: b'hello world'
PASS

=== Test 3: No body (204) ===
Status: 204
Body: b''
PASS

=== Test 4: Incomplete response ===
PASS

=== Test 5: Case-insensitive headers ===
PASS

All tests passed.
```

可以看到 `headers` 的 key 全部是小寫。

## 8.11 本章小結

```
read_response(read_chunk, method)
 │
 ├─ 讀標頭（read_line 直到空行）→ _parse_head
 │    └─ 1xx（101 除外）→ 丟掉，再讀一次
 │
 ├─ 決定內容怎麼讀：
 │    HEAD / 101 / 204 / 304   → 沒有內容
 │    Transfer-Encoding        → _read_chunked（不能同時有 Content-Length）
 │    Content-Length           → copy_body(N)
 │    都沒有                    → copy_body(None)，讀到連線關閉
 │
 └─ 回傳 Response
```

- **緩衝區**讓解析器不受 `recv()` 切法影響，多讀的資料留給下一步。
- **說好的長度沒讀滿就斷線** → `IncompleteResponseError`（18）。
- **格式不對** → `ResponseError`（56）。
- 標頭名稱一律小寫；重複的長度標頭要一致。

### 自我檢查

1. 為什麼讀到空行時 `read_line()` 回傳 `b""`，而不是丟出錯誤？它跟「連線結束」怎麼區分？
2. chunked 長度行寫 `1A`，代表幾個位元組？
3. 一個 HTTP/1.0 回應沒有 `Content-Length` 也沒有 `Transfer-Encoding`，解析器怎麼知道讀完了？

<details><summary>答案</summary>

1. 空行是合法的一行，只是內容為空。「連線結束」的情況是 `read_chunk()` 回傳 `b""`，而且緩衝區裡找不到 `\r\n`，這時 `read_line` 會丟出 `IncompleteResponseError`，不會回傳。
2. 十六進位 1A = 16 + 10 = 26 個位元組。
3. 讀到伺服器關閉連線（`recv()` 回傳 `b""`）為止。

</details>

下一章：[第 9 章　utils.py](09-utils.md)
