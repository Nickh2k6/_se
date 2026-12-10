# 第 11 章　測試

> 檔案：[test_mycurl.py](../test_mycurl.py)（200 行）、[README-testing.md](../README-testing.md)
> 角色：自動檢查 mycurl 的各項功能是否正確，**不需要網路、也不需要啟動伺服器**。

---

## 11.1 怎麼執行

在 `homework/hw1` 目錄下：

```bash
python3 -B -m unittest -v
```

- `-m unittest`：執行 Python 內建的測試框架 `unittest`。它會自動找出所有 `test_` 開頭的檔案，再執行裡面所有 `test_` 開頭的方法。
- `-v`：列出每一個測試的名稱和結果。
- `-B`：不要產生 `__pycache__`。

實際結果：

```text
test_encoded_redirect_location_is_not_encoded_twice (test_mycurl.CliTests) ... ok
test_explicit_get_with_utf8_body (test_mycurl.CliTests) ... ok
test_non_ascii_header_is_sent_as_utf8 (test_mycurl.CliTests) ... ok
test_non_ascii_path_and_query_are_percent_encoded (test_mycurl.CliTests) ... ok
test_redirect_to_another_origin_drops_authorization_and_cookie (test_mycurl.CliTests) ... ok
test_relative_redirect_changes_302_method_and_keeps_307_body (test_mycurl.CliTests) ... ok
test_short_post_gets_full_response_and_uses_response_length (test_mycurl.CliTests) ... ok
test_truncated_download_exits_without_printing_partial_body (test_mycurl.CliTests) ... ok
test_chunked_response_split_at_each_byte (test_mycurl.ResponseTests) ... ok
test_close_delimits_response_when_length_is_unknown (test_mycurl.ResponseTests) ... ok
test_conflicting_response_lengths (test_mycurl.ResponseTests) ... ok
test_head_and_no_body_statuses_finish_at_headers (test_mycurl.ResponseTests) ... ok
test_incomplete_fixed_and_chunked_responses (test_mycurl.ResponseTests) ... ok
test_interim_head_is_followed_by_final_response (test_mycurl.ResponseTests) ... ok
test_invalid_chunk_ending (test_mycurl.ResponseTests) ... ok

----------------------------------------------------------------------
Ran 15 tests in 0.006s

OK
```

15 個測試，0.006 秒就跑完了，因為完全沒有用到真的網路。

## 11.2 核心技巧：假的 socket（第 10～24 行）

```python
class ScriptedSocket:
    def __init__(self, incoming):
        self.incoming = iter(incoming)
        self.sent = []
        self.read_count = 0

    def recv(self, size):
        self.read_count += 1
        return next(self.incoming, b"")

    def sendall(self, data):
        self.sent.append(data)

    def close(self):
        pass
```

**ScriptedSocket** = 「照劇本演出的 socket」。它有真 socket 的 `recv`、`sendall`、`close` 三個方法，但不會連網路：

| 方法 | 真的 socket | ScriptedSocket |
|------|-------------|----------------|
| `recv()` | 從網路收資料 | 從預先準備的清單裡**依序**拿出下一項，拿完了就回傳 `b""` |
| `sendall()` | 送上網路 | 存進 `self.sent` 清單，讓測試**事後檢查**送了什麼 |
| `close()` | 關閉連線 | 什麼都不做 |

- `iter(incoming)`：把清單變成「迭代器」，每次 `next()` 拿下一個。
- `next(self.incoming, b"")`：第二個參數是「拿完了要回傳什麼」。回傳 `b""` 正好模擬「對方關閉連線」。
- `read_count`：記錄 `recv` 被呼叫幾次，用來檢查解析器有沒有**多讀**。

這種「用假物件代替真物件」的技巧，在測試裡叫做 **mock** 或 **test double**。它能成立，就是因為第 7、8 章提到的設計：解析器只需要一個 `read_chunk` 函式，不在乎資料從哪裡來。

## 11.3 解析器測試：`ResponseTests`

這組測試直接呼叫 `read_response(lambda: sock.recv(8192))`，只測解析器。

### 測試 1：每個位元組分開送（第 28～38 行）

```python
wire = (
    b"HTTP/1.1 200 OK\r\nTransfer-Encoding: Chunked\r\n\r\n"
    b"5;demo=yes\r\nhello\r\n7\r\n world\n\r\n0\r\nX-Demo: end\r\n\r\n"
)
for incoming in ([wire], [bytes([byte]) for byte in wire]):
    with self.subTest(chunks=len(incoming)):
        sock = ScriptedSocket(incoming)
        response = read_response(lambda: sock.recv(8192))
        self.assertEqual(response.body, b"hello world\n")
        self.assertEqual(sock.read_count, len(incoming))
```

同一份資料測兩次：

1. `[wire]`：**一次全部**送來
2. `[bytes([byte]) for byte in wire]`：**每次只送 1 個位元組**，這是最極端的切法

兩種情況都必須得到 `hello world\n`。這份資料還特別加了：

- `Chunked`（大寫 C）→ 測試 Transfer-Encoding 的值是否不分大小寫
- `5;demo=yes` → 測試 chunk extension 會被忽略
- `X-Demo: end` → 測試尾端標頭

`assertEqual(sock.read_count, len(incoming))`：`recv` 被呼叫的次數必須**剛好**等於資料的批數。少了代表沒讀完，多了代表結束後還在讀，在真的網路上可能就會卡住等待。

`self.subTest(...)`：在一個測試裡跑多種情況，其中一種失敗時，會清楚標示是哪一種。

### 測試 2：資料不完整（第 40～49 行）

```python
for incoming in (
    b"Content-Length: 5\r\n\r\nhe",                         # 說好 5 個，只給 2 個
    b"Transfer-Encoding: chunked\r\n\r\n5\r\nhe",           # 分段說 5 個，只給 2 個
    b"Transfer-Encoding: chunked\r\n\r\n2\r\nhe\r\n0\r\n",  # 少了最後的空行
):
    ...
    with self.assertRaises(IncompleteResponseError):
        read_response(...)
```

`assertRaises`：檢查「**應該**丟出這個錯誤」。沒丟出錯誤，測試反而失敗。

### 測試 3：HEAD、204、304 不讀內容（第 51～59 行）

三種情況都附上 `Content-Length: 300`，但檢查 body 是空的，而且 `recv` 只被呼叫 **1 次**。證明解析器沒有傻傻地等那 300 個位元組。

### 測試 4：100 Continue（第 61～69 行）

```python
sock = ScriptedSocket([
    b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\n",
    b"Content-Length: 2\r\n\r\nOK",
])
```

注意第一批資料同時包含「中間回應」和「正式回應的開頭」，測試緩衝區能否正確接續。

### 測試 5：讀到連線關閉（第 71～74 行）

```python
sock = ScriptedSocket([b"HTTP/1.0 200 OK\r\n\r\nhel", b"lo"])
self.assertEqual(read_response(...).body, b"hello")
self.assertEqual(sock.read_count, 3)
```

沒有長度資訊，所以要一直讀到 `b""`。共讀 3 次：`hel` 那批、`lo` 那批，以及確認結束的 `b""`。

### 測試 6、7：格式錯誤（第 76～91 行）

- `2\r\nhe!\r\n`：說 2 個位元組，後面卻不是 `\r\n` → `"Missing CRLF"`
- 兩個不同的 `Content-Length`，或 `Transfer-Encoding` 和 `Content-Length` 同時出現 → `ResponseError`

`assertRaisesRegex`：除了錯誤種類，還檢查錯誤訊息要包含指定的文字。

## 11.4 命令列測試：`CliTests`

這組測試執行**整個 `main()`**，從讀參數到輸出結果，只把網路換成假的。

### 測試工具 `run_cli`（第 95～112 行）

```python
def run_cli(self, flags, sockets, url="http://127.0.0.1:8000/start?x=1#section"):
    stdout = SimpleNamespace(buffer=io.BytesIO())
    stderr = io.StringIO()
    argv = ["main.py", *flags, url]
    pending_sockets = iter(sockets)

    def connect(connection, host, port, timeout=None, use_ssl=False):
        connection._sock = next(pending_sockets)

    with (
        patch.object(main.Connection, "connect", connect),
        patch.object(main.sys, "argv", argv),
        patch.object(main.sys, "stdout", stdout),
        patch.object(main.sys, "stderr", stderr),
        self.assertRaises(SystemExit) as result,
    ):
        main.main()
    return result.exception.code, stdout.buffer.getvalue(), stderr.getvalue()
```

**`patch.object(物件, "屬性", 新值)`**：在 `with` 區塊裡，暫時把某個東西**換掉**，離開區塊後自動換回來。

| 被換掉的 | 換成 | 目的 |
|----------|------|------|
| `Connection.connect` | 自己寫的 `connect` | 不真的連網路，直接把 ScriptedSocket 塞進 `connection._sock` |
| `sys.argv` | 測試指定的參數 | 模擬使用者在命令列打的指令 |
| `sys.stdout` | 一個有 `buffer` 屬性的物件 | 攔截輸出，事後檢查。因為 main.py 用的是 `sys.stdout.buffer.write`，所以要提供 `buffer` |
| `sys.stderr` | `io.StringIO()` | 攔截錯誤訊息和 `-v` 輸出 |

- `SimpleNamespace(buffer=...)`：快速建立一個只有 `buffer` 屬性的物件。
- `io.BytesIO()` / `io.StringIO()`：在記憶體裡模擬可以寫入的檔案（位元組版本 / 字串版本）。
- `self.assertRaises(SystemExit)`：`main()` 最後會呼叫 `sys.exit()`，它其實是丟出一個 `SystemExit` 例外。測試把它接住，從 `result.exception.code` 取出結束碼。
- `url` 有預設值，大部分測試不用指定；測試中文網址時才傳入別的網址。
- `sockets` 是一個清單：每次連線就拿下一個 ScriptedSocket。轉址測試會給兩個，第一個給 `/start`，第二個給轉址後的網址。
- `with ( ... , ... ):` 用括號把多個 context manager 包在一起，這是 Python 3.10 開始正式支援的寫法。

最後回傳三個東西：**結束碼、標準輸出的內容、標準錯誤的內容**，讓各個測試檢查。

### 各個命令列測試

| 測試 | 情境 | 檢查重點 |
|------|------|---------|
| `test_short_post_gets_full_response_...` | `-v -d a=1`，回應 10000 位元組分 2 批送來 | 結束碼 0；輸出 10000 個 `x`；只 recv 2 次；送出 `POST /start?x=1`（`#section` 被丟掉）；`Content-Length: 3` |
| `test_explicit_get_with_utf8_body` | `-X GET -d 'name=金門'` | 方法是 GET；`Content-Length: 11`；內容是 UTF-8 |
| `test_relative_redirect_...` | 302 和 307，`Location: next?y=2` | 302：第二次變成 `GET`、沒有內容。307：第二次仍是 `POST`，內容 `a=1` |
| `test_truncated_download_...` | `Content-Length: 5` 只給 `he` | 結束碼 18；**標準輸出是空的**；錯誤訊息有 `3 bytes left to read` |
| `test_redirect_to_another_origin_...` | 從 8000 轉到 8001，帶著 `Authorization` 和 `Cookie` | 第一次有送 Authorization；第二次的 Host 是 `:8001`，而且**沒有** Authorization 和 Cookie；`-v` 顯示 `[redacted]`，**沒有**洩漏 `demo` |
| `test_non_ascii_header_is_sent_as_utf8` | `-v -H 'X-Name: 金門'` | 結束碼 0（不會當掉）；送出的位元組裡有 UTF-8 的 `X-Name: 金門`；`-v` 正確顯示中文 |
| `test_non_ascii_path_and_query_are_percent_encoded` | 網址 `/金門/a%20b?q=金 門&x=1#top` | 請求行是 `GET /%E9%87%91%E9%96%80/a%20b?q=%E9%87%91%20%E9%96%80&x=1`：中文和空白轉碼，原本的 `%20` 不變，`#top` 丟掉 |
| `test_encoded_redirect_location_is_not_encoded_twice` | 302 回傳 `Location: /%E9%87%91` | 下一跳送出 `GET /%E9%87%91`，沒有被轉成 `%25E9...` |

## 11.5 模組自帶的小測試

除了 `test_mycurl.py`，每個模組底部的 `if __name__ == "__main__":` 也有簡單的測試或示範：

```bash
python3 -B url_parser.py       # 5 個網址拆解案例
python3 -B http_request.py     # 印出 4 種請求的原始位元組
python3 -B http_response.py    # 5 個解析案例
python3 -B socket_client.py    # 連 httpbin.org（需要網路）
```

## 11.6 本章小結

- **ScriptedSocket** 用預先準備的資料代替網路，還能記錄送出的內容和 recv 次數。
- **ResponseTests** 只測解析器，重點是「不管怎麼切都正確」、「不多讀」、「不完整要報錯」。
- **CliTests** 用 `patch` 換掉連線、參數、輸出，測試整個命令列流程。
- 能這樣測試，是因為設計時就把「解析」和「網路」分開了。

下一章：[第 12 章　錯誤、結束碼與更多範例](12-errors-and-examples.md)
