# 本機示範伺服器。用固定回應展示 mycurl 如何處理轉址、分段和固定長度的資料。
import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit


class DemoHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def _handle_request(self):
        # 讀滿請求標頭指定的長度，再用網址的路徑選擇示範回應。
        data = self.rfile.read(int(self.headers.get("Content-Length", "0")))
        path = urlsplit(self.path).path

        if path == "/go":
            # 故意回傳相對網址，讓 mycurl 示範如何從 /go 找到 /chunks。
            self._send_fixed(302, location="chunks")
        elif path == "/chunks":
            self._send_chunks()
        elif path == "/echo":
            # 原樣回傳收到的方法和內容，便於確認 -X 和 -d 是怎麼組進請求的。
            method = self.command.encode("ascii")
            self._send_fixed(200, b"method=" + method + b"\ndata=" + data + b"\n")
        elif path == "/large":
            self._send_fixed(200, b"x" * 10_000)
        elif path == "/empty":
            self._send_fixed(204)
        else:
            self._send_fixed(404, b"Not found\n")

    def _send_fixed(self, status, body=b"", location=None):
        # 固定長度以 Content-Length 告知客戶端。204 沒有內容，HEAD 只送標頭。
        self.send_response(status)
        if status != 204:
            self.send_header("Content-Length", str(len(body)))
        if location is not None:
            self.send_header("Location", location)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def _send_chunks(self):
        # 用兩段資料展示 chunked 格式，最後一段長度為零。
        self.send_response(200)
        self.send_header("Content-Type", "text/plain")
        self.send_header("Transfer-Encoding", "chunked")
        self.end_headers()
        if self.command != "HEAD":
            for chunk in (b"hello", b" world\n"):
                # X 會將長度格式化成十六進位，接著寫出段長、內容和行尾。
                self.wfile.write(f"{len(chunk):X}\r\n".encode("ascii") + chunk + b"\r\n")
            self.wfile.write(b"0\r\n\r\n")

    # BaseHTTPRequestHandler 會用 do_方法名稱 分派請求，三種方法共用同一個處理流程。
    do_GET = _handle_request
    do_POST = _handle_request
    do_HEAD = _handle_request


def main():
    parser = argparse.ArgumentParser(description="Local HTTP/1.1 demo for mycurl")
    parser.add_argument("--port", type=int, default=8000)
    args = parser.parse_args()
    # 127.0.0.1 是本機位址，讓同一台電腦上的 mycurl 連進來做示範。
    with ThreadingHTTPServer(("127.0.0.1", args.port), DemoHandler) as server:
        print(f"Demo server: http://127.0.0.1:{server.server_port}", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
