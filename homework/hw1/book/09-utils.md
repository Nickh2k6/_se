# 第 9 章　utils.py：除錯輸出

> 檔案：[utils.py](../utils.py)（52 行）
> 角色：`-v` 模式下，把程式每一步做了什麼印出來；同時把密碼之類的敏感資料遮住。

---

## 9.1 全域開關（第 3～8 行）

```python
VERBOSE = False

def set_verbose(enabled):
    global VERBOSE
    VERBOSE = enabled
```

`VERBOSE` 是整個模組共用的開關，預設是關的。`main()` 一開始就呼叫 `set_verbose(args.verbose)`，有 `-v` 就打開。

`global VERBOSE` 是必要的：沒有這行的話，`VERBOSE = enabled` 會在函式裡建立一個**新的區域變數**，函式結束就消失，模組層級的 `VERBOSE` 完全不會改變。

**為什麼用全域變數，而不是把 verbose 當參數一路傳下去？** 因為 `debug_print` 在 main、socket_client、http_response 裡到處都會用到。如果用參數傳，每個函式都要多一個 `verbose` 參數，非常麻煩。除錯開關這種「整個程式共用一份的設定」很適合放在全域。

📌 其他模組是寫 `from utils import debug_print`，拿到的是**函式**，函式執行時才去讀 `utils.VERBOSE` 當下的值，所以 `set_verbose` 改了之後，大家都看得到。如果其他模組寫的是 `from utils import VERBOSE`，就會拿到 import 當下的值（`False`）的一份拷貝，之後怎麼改都不會變。

## 9.2 `debug_print()`（第 11～14 行）

```python
def debug_print(msg):
    if VERBOSE:
        print(msg, file=sys.stderr)
```

開關打開才印，而且印到**標準錯誤**。

`print(..., file=sys.stderr)` 是 `print` 的一個參數，指定要印到哪裡，預設是 `sys.stdout`。

📌 寫到 stderr 的好處（第 1 章提過）：

```bash
python3 main.py -v http://127.0.0.1:8000/chunks > out.txt
```

除錯訊息照樣顯示在螢幕上，`out.txt` 裡只會有乾淨的 `hello world`。

## 9.3 `debug_http_head()`：印出標頭並遮住敏感資料（第 17～33 行）

```python
def debug_http_head(prefix, raw_head):
    if not VERBOSE:
        return
    try:
        text = raw_head.decode("utf-8")
    except UnicodeDecodeError:
        text = raw_head.decode("latin-1")
    first_line, *headers = text.split("\r\n")
    debug_print(f"{prefix} {first_line}")
    for header in headers:
        name, _, _ = header.partition(":")
        if name.lower() in {"authorization", "proxy-authorization", "cookie", "set-cookie"}:
            header = f"{name}: [redacted]"
        debug_print(f"{prefix} {header}")
    debug_print(prefix)
```

- `prefix`：送出的請求用 `">"`，收到的回應用 `"<"`。
- **先試 UTF-8，失敗再用 Latin-1**：送出的標頭是用 UTF-8 編碼的，用 UTF-8 解讀，`-H 'X-Name: 金門'` 才會正確顯示成 `金門`。但伺服器送來的標頭不一定是合法的 UTF-8，這時 `decode("utf-8")` 會丟出 `UnicodeDecodeError`，就改用 Latin-1。Latin-1 能解讀任何位元組，所以一定不會出錯。這段只影響**畫面上的顯示**，不影響實際送出或解析的資料。
- `first_line, *headers = [...]`：**解包**。第一個元素放進 `first_line`，**剩下的全部**放進 `headers` 清單。`*` 代表「其餘全部」。
- `name, _, _ = header.partition(":")`：只要冒號前面的名稱。`_` 是慣用的變數名稱，意思是「這個值我不需要」。
- 最後的 `debug_print(prefix)` 只印一個 `>` 或 `<`，代表標頭結束的空行。

**遮蔽（redact）**：以下四種標頭會攜帶密碼、登入憑證：

| 標頭 | 內容 |
|------|------|
| `Authorization` | 帳號密碼（Basic Auth 的 Base64 很容易被還原） |
| `Proxy-Authorization` | 代理伺服器的帳號密碼 |
| `Cookie` | 登入狀態，拿到就能冒充你 |
| `Set-Cookie` | 伺服器發給你的 Cookie |

如果直接印出來，截圖、錄影、貼到網路上問問題時，就會不小心洩漏。所以只保留名稱，值換成 `[redacted]`（已遮蔽）。

實際執行 `--user alice:secret`：

```text
> GET /echo HTTP/1.1
> Host: 127.0.0.1:8000
> User-Agent: mycurl/1.0
> Connection: close
> Authorization: [redacted]
>
```

📌 遮蔽**只發生在除錯輸出**。實際送出去的請求裡，`Authorization` 的值還是完整的，不然伺服器沒辦法驗證身分。

## 9.4 `escape_bytes()`（第 36～52 行）

```python
def escape_bytes(data):
    result = []
    for b in data:
        if b == 0x5c:   result.append("\\\\")     # 反斜線本身
        elif b == 0x0d: result.append("\\r")
        elif b == 0x0a: result.append("\\n")
        elif b == 0x09: result.append("\\t")
        elif 0x20 <= b <= 0x7e: result.append(chr(b))   # 看得見的 ASCII 字元
        else: result.append("\\x{:02x}".format(b))     # 其他用 \xNN 表示
    return "".join(result)
```

把位元組轉成「人看得懂」的字串，看不見的字元改用跳脫符號表示：

```python
escape_bytes(b"hi\r\n\x00")  →  'hi\\r\\n\\x00'   # 螢幕上顯示為 hi\r\n\x00
```

- 對 bytes 跑 `for` 迴圈，每次拿到的是一個 **0～255 的整數**，不是字元。
- `0x20`～`0x7e` 是 ASCII 中所有看得見的字元（空白到 `~`）。
- `chr(b)`：數字轉成對應的字元，例如 `chr(65)` = `'A'`。
- `"{:02x}".format(b)`：轉成兩位數的十六進位，例如 0 → `00`、255 → `ff`。
- 反斜線要特別處理，否則原本資料裡的 `\` 會跟跳脫符號的 `\` 搞混。

📌 **這個函式目前沒有任何地方使用**（可以用 `grep -n escape_bytes *.py` 確認，只會找到它自己的定義）。它應該是開發過程中留下的工具函式。保留著不會影響程式執行。

## 9.5 本章小結

| 函式 | 用途 | 誰在用 |
|------|------|--------|
| `set_verbose` | 打開或關閉 `-v` | main |
| `debug_print` | `-v` 時印到 stderr | main、socket_client、http_response |
| `debug_http_head` | 印出標頭並遮住敏感值 | main（`>`）、http_response（`<`） |
| `escape_bytes` | 位元組轉可讀字串 | 目前沒有 |

下一章：[第 10 章　demo_server.py](10-demo-server.md)
