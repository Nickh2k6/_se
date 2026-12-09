import json
import os
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import psycopg
from psycopg.rows import dict_row


def connect_database():
    return psycopg.connect(
        host=os.environ["POSTGRES_HOST"],
        dbname=os.environ["POSTGRES_DB"],
        user=os.environ["POSTGRES_USER"],
        password=os.environ["POSTGRES_PASSWORD"],
        connect_timeout=3,
        row_factory=dict_row,
    )


def serialize_message(row):
    return {**row, "created_at": row["created_at"].isoformat()}


class MessageHandler(BaseHTTPRequestHandler):
    def send_json(self, status, data):
        payload = json.dumps(data, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def database_unavailable(self, error):
        self.log_error("PostgreSQL error: %s", type(error).__name__)
        self.send_json(HTTPStatus.SERVICE_UNAVAILABLE, {"error": "資料庫暫時無法使用。"})

    def do_GET(self):
        if self.path not in ("/api/health", "/api/messages"):
            self.send_json(HTTPStatus.NOT_FOUND, {"error": "找不到這個網址。"})
            return

        try:
            with connect_database() as connection:
                if self.path == "/api/health":
                    # 同時確認資料庫連得上且留言表已建立。
                    connection.execute("SELECT 1 FROM messages LIMIT 1")
                    result = {"status": "ok"}
                else:
                    rows = connection.execute(
                        "SELECT id, body, created_at FROM messages ORDER BY id DESC LIMIT 20"
                    ).fetchall()
                    result = {"messages": [serialize_message(row) for row in rows]}
        except psycopg.Error as error:
            self.database_unavailable(error)
            return

        self.send_json(HTTPStatus.OK, result)

    def do_POST(self):
        if self.path != "/api/messages":
            self.send_json(HTTPStatus.NOT_FOUND, {"error": "找不到這個網址。"})
            return

        if self.headers.get_content_type() != "application/json":
            self.send_json(HTTPStatus.UNSUPPORTED_MEDIA_TYPE, {"error": "請使用 JSON 格式。"})
            return

        try:
            size = int(self.headers.get("Content-Length", "0"))
            if not 1 <= size <= 4096:
                raise ValueError
            data = json.loads(self.rfile.read(size))
            body = data.get("body") if isinstance(data, dict) else None
            if not isinstance(body, str):
                raise ValueError
            body = body.strip()
            body.encode("utf-8")
            if not 1 <= len(body) <= 280 or "\x00" in body:
                raise ValueError
        except ValueError:
            self.send_json(HTTPStatus.BAD_REQUEST, {"error": "請輸入 1 到 280 個字的留言。"})
            return

        try:
            # 用查詢參數傳入文字，在回覆成功前送出資料庫交易。
            with connect_database() as connection:
                row = connection.execute(
                    "INSERT INTO messages (body) VALUES (%s) RETURNING id, body, created_at",
                    (body,),
                ).fetchone()
        except psycopg.Error as error:
            self.database_unavailable(error)
            return

        self.send_json(HTTPStatus.CREATED, serialize_message(row))


if __name__ == "__main__":
    with ThreadingHTTPServer(("0.0.0.0", 8000), MessageHandler) as server:
        print("Message API listening on port 8000.")
        server.serve_forever()
