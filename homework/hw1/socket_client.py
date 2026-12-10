# 管理連線的開關和位元組的收送。收到的資料交給 http_response 解析。
import socket
import ssl
from http_response import read_response
from utils import debug_print

RECV_BUF_SIZE = 8192


class ConnectionError(Exception):
    pass


class DNSResolutionError(ConnectionError):
    pass


class ConnectionRefusedError(ConnectionError):
    pass


class TimeoutError(ConnectionError):
    pass


class Connection:
    def __init__(self):
        self._sock = None
        self._ssl_sock = None

    def connect(self, host, port, timeout=None, use_ssl=False):
        # DNS 是把主機名稱轉成 IP 位址的機制。AF_UNSPEC 讓查詢接受 IPv4 和 IPv6。
        try:
            addrinfos = socket.getaddrinfo(host, port, socket.AF_UNSPEC, socket.SOCK_STREAM)
        except socket.gaierror as e:
            raise DNSResolutionError("Could not resolve host '{}': {}".format(host, e))

        if not addrinfos:
            raise DNSResolutionError("Could not resolve host: {}".format(host))

        resolved = ", ".join(dict.fromkeys(info[4][0] for info in addrinfos))
        debug_print(f"* Resolved {host}: {resolved}")
        # 同一個主機可能有多個位址。逐一嘗試，連上就停止，全部失敗就回報最後的錯誤。
        last_error = None
        for family, socktype, proto, canonname, sockaddr in addrinfos:
            sock = None
            try:
                sock = socket.socket(family, socktype, proto)
                if timeout is not None:
                    # 限制個別連線與收送操作的等待時間。
                    sock.settimeout(timeout)
                debug_print("* Connecting to {}:{}".format(sockaddr[0], sockaddr[1]))
                sock.connect(sockaddr)
                self._sock = sock
                break
            except socket.timeout:
                last_error = TimeoutError("Connection to {}:{} timed out".format(host, port))
                if sock is not None:
                    sock.close()
            except OSError as e:
                last_error = ConnectionRefusedError(
                    "Cannot connect to {}:{} - {}".format(host, port, e))
                if sock is not None:
                    sock.close()

        if self._sock is None:
            if last_error:
                raise last_error
            raise ConnectionError("Failed to connect to {}:{}".format(host, port))

        if use_ssl:
            # HTTPS 在 TCP 上加一層 TLS（加密傳輸）。預設設定會檢查憑證及主機名稱。
            ctx = ssl.create_default_context()
            try:
                self._ssl_sock = ctx.wrap_socket(self._sock, server_hostname=host)
            except socket.timeout as error:
                raise TimeoutError("TLS handshake timed out") from error
            except OSError as error:
                raise ConnectionError(f"TLS handshake failed: {error}") from error
            debug_print(f"* TLS: {self._ssl_sock.version()}")

        debug_print("* Connected to {}:{}".format(host, port))

    def send(self, data):
        # HTTPS 走 TLS 包裝後的 socket。sendall() 會送出所有位元組，失敗則拋出例外。
        sock = self._ssl_sock or self._sock
        try:
            sock.sendall(data)
        except socket.timeout as error:
            raise TimeoutError("Send timed out") from error
        except OSError as error:
            raise ConnectionError(f"Send failed: {error}") from error
        debug_print(f"* Sent {len(data)} bytes")

    def receive(self, method="GET", timeout=None, on_progress=None):
        sock = self._ssl_sock or self._sock
        if timeout is not None:
            sock.settimeout(timeout)

        # 每次最多取 8192 個位元組。一次 recv() 可能收到半行，也可能收到好幾行。
        # recv() 回傳 b"" 代表對方已結束傳送，由上層判斷回應是否完整。
        def read_chunk():
            try:
                chunk = sock.recv(RECV_BUF_SIZE)
            except socket.timeout as error:
                raise TimeoutError("Receive timed out") from error
            except OSError as error:
                raise ConnectionError(f"Receive failed: {error}") from error
            debug_print(f"* recv(): {len(chunk)} bytes")
            return chunk

        # 傳入讀取函式，由解析器按標頭與內容的格式決定何時再讀、何時停止。
        return read_response(read_chunk, method, on_progress)

    def close(self):
        # 關閉已建立的連線並清空參考，讓後續再呼叫 close() 時能直接跳過。
        if self._ssl_sock:
            try:
                self._ssl_sock.close()
            except OSError:
                pass
            self._ssl_sock = None
        if self._sock:
            try:
                self._sock.close()
            except OSError:
                pass
            self._sock = None

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()


if __name__ == "__main__":
    import utils
    utils.set_verbose(True)

    print("=== Test: HTTP GET httpbin.org ===")
    try:
        conn = Connection()
        conn.connect("httpbin.org", 80, timeout=5)
        conn.send(b"GET /ip HTTP/1.1\r\nHost: httpbin.org\r\nConnection: close\r\n\r\n")
        resp = conn.receive(timeout=5)
        print(resp.body.decode("utf-8", errors="replace"))
        conn.close()
    except Exception as e:
        print("Error: {}".format(e))

    print("=== Test: HTTPS GET httpbin.org ===")
    try:
        conn = Connection()
        conn.connect("httpbin.org", 443, timeout=5, use_ssl=True)
        conn.send(b"GET /ip HTTP/1.1\r\nHost: httpbin.org\r\nConnection: close\r\n\r\n")
        resp = conn.receive(timeout=5)
        print(resp.body.decode("utf-8", errors="replace"))
        conn.close()
    except Exception as e:
        print("Error: {}".format(e))
