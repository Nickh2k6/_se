# 第 7 章　socket_client.py：連線與收送

> 檔案：[socket_client.py](../socket_client.py)（161 行）
> 角色：管理一條網路連線。負責查 IP、撥號、加密、送出位元組、收回位元組、掛斷。
> 它**不理解 HTTP**。收到的位元組全部交給 `http_response` 去解讀。

---

## 7.1 自訂的錯誤種類（第 10～23 行）

```python
class ConnectionError(Exception): pass
class DNSResolutionError(ConnectionError): pass
class ConnectionRefusedError(ConnectionError): pass
class TimeoutError(ConnectionError): pass
```

```
ConnectionError          ← 所有連線問題的總稱
 ├─ DNSResolutionError   ← 查不到主機的 IP
 ├─ ConnectionRefusedError ← 打過去但對方不接（例如伺服器沒開）
 └─ TimeoutError         ← 等太久
```

📌 這四個名字裡有三個跟 Python **內建**的錯誤類別同名（`ConnectionError`、`ConnectionRefusedError`、`TimeoutError`）。在這個檔案裡，自己定義的版本會**蓋過**內建的版本。這就是為什麼 main.py import 時要寫 `ConnectionError as ConnError`，提醒讀者這是 socket_client 的版本。

**為什麼要自己定義？** socket 出錯時，Python 會丟出各式各樣的錯誤（`socket.gaierror`、`socket.timeout`、`OSError`……）。這個模組把它們統一**翻譯**成上面四種，main.py 只要處理這四種就好，不需要知道 socket 的細節。

## 7.2 `Connection` 類別（第 26～29 行）

```python
RECV_BUF_SIZE = 8192

class Connection:
    def __init__(self):
        self._sock = None
        self._ssl_sock = None
```

一個 `Connection` 物件代表一條連線。它記住兩個 socket：

- `_sock`：普通的 TCP socket
- `_ssl_sock`：HTTPS 時，包上 TLS 加密之後的 socket

變數名稱前面的底線 `_` 是 Python 的慣例，意思是「這是內部使用的，外面的人不要直接碰」。

## 7.3 `connect()`：撥號（第 31～82 行）

### 步驟 1：DNS 查詢

```python
try:
    addrinfos = socket.getaddrinfo(host, port, socket.AF_UNSPEC, socket.SOCK_STREAM)
except socket.gaierror as e:
    raise DNSResolutionError("Could not resolve host '{}': {}".format(host, e))
```

`getaddrinfo` 會問 DNS：「這個主機名稱的 IP 是多少？」

- `socket.AF_UNSPEC`：IPv4 和 IPv6 都可以。
- `socket.SOCK_STREAM`：要的是 TCP 連線（串流式、保證順序）。
- 查不到時會丟出 `socket.gaierror`（gai = **g**et**a**ddr**i**nfo），這裡把它翻譯成 `DNSResolutionError`。

回傳值是一個清單，每一項是一個 5 元素的 tuple：

```python
(family, socktype, proto, canonname, sockaddr)
#  ↑ IPv4 或 IPv6              ↑ ('127.0.0.1', 8000) 這樣的 (IP, 連接埠)
```

一個主機可能有好幾個 IP（例如同時有 IPv4 和 IPv6，或大網站有多台伺服器），所以是清單。

```python
resolved = ", ".join(dict.fromkeys(info[4][0] for info in addrinfos))
debug_print(f"* Resolved {host}: {resolved}")
```

`info[4][0]` 取出每一項的 IP。同一個 IP 可能重複出現，`dict.fromkeys(...)` 是一個去除重複的小技巧：dict 的 key 不能重複，而且會保留順序。實際輸出：

```text
* Resolved 127.0.0.1: 127.0.0.1
```

### 步驟 2：逐一嘗試連線

```python
last_error = None
for family, socktype, proto, canonname, sockaddr in addrinfos:
    sock = None
    try:
        sock = socket.socket(family, socktype, proto)
        if timeout is not None:
            sock.settimeout(timeout)
        debug_print("* Connecting to {}:{}".format(sockaddr[0], sockaddr[1]))
        sock.connect(sockaddr)
        self._sock = sock
        break
    except socket.timeout:
        last_error = TimeoutError(...)
        if sock is not None: sock.close()
    except OSError as e:
        last_error = ConnectionRefusedError(...)
        if sock is not None: sock.close()
```

對清單中的每一個位址：

1. `socket.socket(...)`：建立一支「聽筒」
2. `settimeout(timeout)`：有 `-m` 的話，設定最多等幾秒。📌 這個設定會一直**留在這個 socket 上**，之後的 `send` 和 `recv` 也會套用同樣的時間限制。
3. `sock.connect(sockaddr)`：撥號
4. 成功就記下來，`break` 跳出迴圈
5. 失敗就關掉這支聽筒，記下錯誤，**試下一個位址**

📌 `except socket.timeout` 一定要寫在 `except OSError` **前面**。因為 `socket.timeout` 是 `OSError` 的子類別（在 Python 3.10 中，它其實就是內建的 `TimeoutError`），順序寫反的話，逾時會被當成「連線被拒」。

```python
if self._sock is None:
    if last_error:
        raise last_error
    raise ConnectionError("Failed to connect to {}:{}".format(host, port))
```

全部位址都失敗，就丟出最後一個錯誤。實際例子（8999 埠沒有伺服器在跑）：

```text
Error: Cannot connect to 127.0.0.1:8999 - [Errno 111] Connection refused
```

### 步驟 3：HTTPS 的話包上 TLS

```python
if use_ssl:
    ctx = ssl.create_default_context()
    try:
        self._ssl_sock = ctx.wrap_socket(self._sock, server_hostname=host)
    except socket.timeout as error:
        raise TimeoutError("TLS handshake timed out") from error
    except OSError as error:
        raise ConnectionError(f"TLS handshake failed: {error}") from error
    debug_print(f"* TLS: {self._ssl_sock.version()}")
```

- `ssl.create_default_context()`：建立一份「安全的預設設定」，會**檢查伺服器憑證**是否由可信任的機構簽發，以及憑證上的名稱是否符合。
- `wrap_socket(..., server_hostname=host)`：把普通 socket 包成加密 socket，並進行 **TLS 握手**（雙方交換金鑰、確認身分）。`server_hostname` 告訴 TLS「我要找的是這個網站」，用來核對憑證。
- 憑證不對（例如假網站）會丟出 `ssl.SSLError`，它是 `OSError` 的子類別，所以會被翻譯成 `ConnectionError`，結束碼 7。
- 成功後印出 TLS 版本，例如 `* TLS: TLSv1.3`。

包好之後，在 `_ssl_sock` 上讀寫的資料會自動加密和解密，對上層程式來說，用法跟普通 socket 一樣。

```python
debug_print("* Connected to {}:{}".format(host, port))
```

## 7.4 `send()`：送出（第 84～93 行）

```python
def send(self, data):
    sock = self._ssl_sock or self._sock
    try:
        sock.sendall(data)
    except socket.timeout as error:
        raise TimeoutError("Send timed out") from error
    except OSError as error:
        raise ConnectionError(f"Send failed: {error}") from error
    debug_print(f"* Sent {len(data)} bytes")
```

- `self._ssl_sock or self._sock`：有加密 socket 就用它，沒有就用普通的。
- **`sendall` vs `send`**：socket 的 `send()` 不保證一次送完，可能只送出一部分，然後回傳實際送了多少。`sendall()` 會自動重複送，**直到全部送完**為止。

## 7.5 `receive()`：接收（第 95～113 行）

```python
def receive(self, method="GET", timeout=None, on_progress=None):
    sock = self._ssl_sock or self._sock
    if timeout is not None:
        sock.settimeout(timeout)

    def read_chunk():
        try:
            chunk = sock.recv(RECV_BUF_SIZE)
        except socket.timeout as error:
            raise TimeoutError("Receive timed out") from error
        except OSError as error:
            raise ConnectionError(f"Receive failed: {error}") from error
        debug_print(f"* recv(): {len(chunk)} bytes")
        return chunk

    return read_response(read_chunk, method, on_progress)
```

這個函式很短，但它是**整個專案設計最巧妙的地方**。

**`receive` 自己不讀資料**，它只是：

1. 定義一個小函式 `read_chunk()`，功能是「從 socket 讀一批資料回來」
2. 把這個函式交給 `read_response()`
3. 由 `read_response()` 決定**什麼時候讀、讀幾次、什麼時候停**

**`sock.recv(8192)`** 的行為：

| 情況 | 回傳 |
|------|------|
| 有資料可讀 | 1～8192 個位元組（**不一定剛好 8192**，有多少給多少） |
| 對方已經關閉連線 | `b""`（空的位元組）|
| 還沒有資料 | 停在這裡等，直到有資料、對方關閉，或逾時 |

📌 `b""` 是「對方掛電話了」的信號。解析器靠它判斷「連線結束」，也靠它判斷「資料不完整」：說好要 10 個位元組，才收到 5 個就斷線了。

**為什麼要這樣設計？** 因為 socket_client 不懂 HTTP，不知道回應要讀到哪裡為止。這件事只有解析器知道（看 `Content-Length` 或 chunked）。讓解析器自己控制讀取，就不會多讀也不會少讀。

另一個好處是**容易測試**：測試時只要換一個 `read_chunk`，例如從一個清單裡依序拿出預先準備好的位元組，就能在不連網路的情況下測試解析器（第 11 章）。

這裡的 `read_chunk` 用到了 **closure**：它是在 `receive` 裡面定義的，所以能使用外層的 `sock` 變數。

📌 `main.py` 呼叫 `receive` 時沒有傳 `timeout`，因為 `connect` 時已經用 `settimeout` 設好了（見 7.3），會一直沿用。

## 7.6 `close()`：掛斷（第 115～128 行）

```python
def close(self):
    if self._ssl_sock:
        try: self._ssl_sock.close()
        except OSError: pass
        self._ssl_sock = None
    if self._sock:
        try: self._sock.close()
        except OSError: pass
        self._sock = None
```

- 先關加密層，再關底層 socket。
- 關閉時出錯就忽略（`pass`），因為反正都要結束了。
- 關完設成 `None`，所以**重複呼叫 `close()` 也安全**：第二次呼叫時兩個 `if` 都不成立，什麼都不做。這很重要，因為 main.py 的 `finally` 一定會呼叫 `close()`，就算 `connect()` 失敗、根本沒連上也一樣。

## 7.7 `__enter__` / `__exit__`（第 130～134 行）

```python
def __enter__(self):
    return self

def __exit__(self, *args):
    self.close()
```

有了這兩個方法，`Connection` 就能搭配 `with` 使用：

```python
with Connection() as conn:
    conn.connect(...)
    ...
# 離開 with 時自動 close()
```

不過 main.py 沒有使用 `with`，而是用 `try/finally` 自己呼叫 `close()`，效果相同。這兩個方法是給其他使用方式準備的。

## 7.8 自我測試（第 137～161 行）

直接執行 `python3 socket_client.py`，會嘗試連到 `httpbin.org`（一個專門給人測試 HTTP 的公開網站），分別用 HTTP 和 HTTPS 抓 `/ip`。**需要網路**，所以在沒有網路的環境會印出錯誤，這是正常的。

## 7.9 本章小結

```
connect(host, port)
  ├─ getaddrinfo：DNS 查 IP          失敗 → DNSResolutionError（6）
  ├─ 逐一嘗試 socket.connect          失敗 → ConnectionRefusedError（7）/ TimeoutError（28）
  └─ https？wrap_socket 包 TLS        失敗 → ConnectionError（7）/ TimeoutError（28）

send(data)       sendall 全部送出
receive(method)  把 read_chunk 交給 read_response，由解析器控制讀取
close()          關閉，可以重複呼叫
```

### 自我檢查

1. `recv()` 回傳 `b""` 代表什麼？
2. 為什麼 `receive` 不自己寫一個迴圈把所有資料讀完？

<details><summary>答案</summary>

1. 對方已經關閉連線，不會再有資料了。
2. 它不懂 HTTP，不知道回應要讀到哪裡。如果一直讀到連線關閉，遇到不會主動關閉連線的伺服器就會卡住；遇到說好長度卻提早斷線的情況，也分辨不出資料不完整。交給懂 HTTP 的解析器來決定，才能剛好讀到回應結束。

</details>

下一章：[第 8 章　http_response.py](08-http-response.md)
