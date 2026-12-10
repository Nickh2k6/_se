import io
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import main
from http_response import IncompleteResponseError, ResponseError, read_response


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


class ResponseTests(unittest.TestCase):
    def test_chunked_response_split_at_each_byte(self):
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

    def test_incomplete_fixed_and_chunked_responses(self):
        for incoming in (
            b"Content-Length: 5\r\n\r\nhe",
            b"Transfer-Encoding: chunked\r\n\r\n5\r\nhe",
            b"Transfer-Encoding: chunked\r\n\r\n2\r\nhe\r\n0\r\n",
        ):
            with self.subTest(incoming=incoming):
                sock = ScriptedSocket([b"HTTP/1.1 200 OK\r\n" + incoming])
                with self.assertRaises(IncompleteResponseError):
                    read_response(lambda: sock.recv(8192))

    def test_head_and_no_body_statuses_finish_at_headers(self):
        for method, status in (("HEAD", 200), ("GET", 204), ("GET", 304)):
            with self.subTest(method=method, status=status):
                sock = ScriptedSocket([
                    f"HTTP/1.1 {status} Test\r\nContent-Length: 300\r\n\r\n".encode()
                ])
                response = read_response(lambda: sock.recv(8192), method)
                self.assertEqual(response.body, b"")
                self.assertEqual(sock.read_count, 1)

    def test_interim_head_is_followed_by_final_response(self):
        sock = ScriptedSocket([
            b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\n",
            b"Content-Length: 2\r\n\r\nOK",
        ])
        response = read_response(lambda: sock.recv(8192))
        self.assertEqual(response.status_code, 200)
        self.assertEqual(response.body, b"OK")
        self.assertEqual(sock.read_count, 2)

    def test_close_delimits_response_when_length_is_unknown(self):
        sock = ScriptedSocket([b"HTTP/1.0 200 OK\r\n\r\nhel", b"lo"])
        self.assertEqual(read_response(lambda: sock.recv(8192)).body, b"hello")
        self.assertEqual(sock.read_count, 3)

    def test_invalid_chunk_ending(self):
        sock = ScriptedSocket([
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhe!\r\n"
        ])
        with self.assertRaisesRegex(ResponseError, "Missing CRLF"):
            read_response(lambda: sock.recv(8192))

    def test_conflicting_response_lengths(self):
        for headers in (
            b"Content-Length: 1\r\nContent-Length: 2\r\n",
            b"Transfer-Encoding: chunked\r\nContent-Length: 1\r\n",
        ):
            with self.subTest(headers=headers):
                sock = ScriptedSocket([b"HTTP/1.1 200 OK\r\n" + headers + b"\r\n"])
                with self.assertRaises(ResponseError):
                    read_response(lambda: sock.recv(8192))


class CliTests(unittest.TestCase):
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

    def test_short_post_gets_full_response_and_uses_response_length(self):
        peer = ScriptedSocket([
            b"HTTP/1.1 200 OK\r\nContent-Length: 10000\r\n\r\n" + b"x" * 8000,
            b"x" * 2000,
        ])
        code, body, trace = self.run_cli(["-v", "-d", "a=1"], [peer])
        self.assertEqual(code, 0)
        self.assertEqual(body, b"x" * 10_000)
        self.assertEqual(peer.read_count, 2)
        self.assertIn(b"POST /start?x=1 HTTP/1.1\r\n", peer.sent[0])
        self.assertIn(b"Content-Length: 3\r\n", peer.sent[0])
        self.assertIn("Body framing: Content-Length: 10000", trace)

    def test_explicit_get_with_utf8_body(self):
        peer = ScriptedSocket([b"HTTP/1.1 204 No Content\r\n\r\n"])
        code, _, _ = self.run_cli(["-X", "GET", "-d", "name=金門"], [peer])
        self.assertEqual(code, 0)
        self.assertTrue(peer.sent[0].startswith(b"GET /start?x=1 HTTP/1.1\r\n"))
        self.assertIn(b"Content-Length: 11\r\n", peer.sent[0])
        self.assertTrue(peer.sent[0].endswith("name=金門".encode("utf-8")))

    def test_relative_redirect_changes_302_method_and_keeps_307_body(self):
        for status, method, body in ((302, b"GET", b""), (307, b"POST", b"a=1")):
            with self.subTest(status=status):
                first = ScriptedSocket([
                    f"HTTP/1.1 {status} Redirect\r\nLocation: next?y=2\r\n"
                    "Content-Length: 0\r\n\r\n".encode()
                ])
                second = ScriptedSocket([b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nOK"])
                code, output, _ = self.run_cli(["-L", "-d", "a=1"], [first, second])
                self.assertEqual((code, output), (0, b"OK"))
                self.assertTrue(second.sent[0].startswith(method + b" /next?y=2 HTTP/1.1\r\n"))
                self.assertEqual(second.sent[0].split(b"\r\n\r\n", 1)[1], body)

    def test_truncated_download_exits_without_printing_partial_body(self):
        peer = ScriptedSocket([b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhe"])
        code, output, error = self.run_cli([], [peer])
        self.assertEqual((code, output), (18, b""))
        self.assertIn("3 bytes left to read", error)

    def test_redirect_to_another_origin_drops_authorization_and_cookie(self):
        first = ScriptedSocket([
            b"HTTP/1.1 302 Found\r\nLocation: http://127.0.0.1:8001/next\r\n"
            b"Content-Length: 0\r\n\r\n"
        ])
        second = ScriptedSocket([b"HTTP/1.1 204 No Content\r\n\r\n"])
        code, _, trace = self.run_cli(
            ["-v", "-L", "-H", "Authorization: demo", "-H", "Cookie: demo=1"],
            [first, second],
        )
        self.assertEqual(code, 0)
        self.assertIn(b"Authorization: demo\r\n", first.sent[0])
        self.assertIn(b"Host: 127.0.0.1:8001\r\n", second.sent[0])
        self.assertNotIn(b"Authorization:", second.sent[0])
        self.assertNotIn(b"Cookie:", second.sent[0])
        self.assertIn("Authorization: [redacted]", trace)
        self.assertNotIn("Authorization: demo", trace)

    def test_non_ascii_header_is_sent_as_utf8(self):
        peer = ScriptedSocket([b"HTTP/1.1 204 No Content\r\n\r\n"])
        code, _, trace = self.run_cli(["-v", "-H", "X-Name: 金門"], [peer])
        self.assertEqual(code, 0)
        self.assertIn("X-Name: 金門\r\n".encode("utf-8"), peer.sent[0])
        self.assertIn("> X-Name: 金門", trace)

    def test_non_ascii_path_and_query_are_percent_encoded(self):
        peer = ScriptedSocket([b"HTTP/1.1 204 No Content\r\n\r\n"])
        code, _, _ = self.run_cli(
            [], [peer], url="http://127.0.0.1:8000/金門/a%20b?q=金 門&x=1#top"
        )
        self.assertEqual(code, 0)
        self.assertTrue(peer.sent[0].startswith(
            b"GET /%E9%87%91%E9%96%80/a%20b?q=%E9%87%91%20%E9%96%80&x=1 HTTP/1.1\r\n"
        ))

    def test_encoded_redirect_location_is_not_encoded_twice(self):
        first = ScriptedSocket([
            b"HTTP/1.1 302 Found\r\nLocation: /%E9%87%91\r\nContent-Length: 0\r\n\r\n"
        ])
        second = ScriptedSocket([b"HTTP/1.1 204 No Content\r\n\r\n"])
        code, _, _ = self.run_cli(["-L"], [first, second])
        self.assertEqual(code, 0)
        self.assertTrue(second.sent[0].startswith(b"GET /%E9%87%91 HTTP/1.1\r\n"))


if __name__ == "__main__":
    unittest.main()
