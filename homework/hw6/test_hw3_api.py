"""透過真實 HTTP 請求測試 HW3 的網頁和 API。"""

from contextlib import ExitStack
from datetime import timedelta
import json
from threading import Thread
import unittest
from urllib.error import HTTPError
from urllib.request import urlopen

from hw3_fixture import NOW, fixture_server


class ApiTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        resources = ExitStack()
        cls.addClassCleanup(resources.close)
        http_server = resources.enter_context(fixture_server())
        thread = Thread(target=http_server.serve_forever, daemon=True)
        thread.start()
        cls.addClassCleanup(thread.join)
        cls.addClassCleanup(http_server.shutdown)
        cls.base_url = f"http://127.0.0.1:{http_server.server_port}"

    def get(self, path):
        try:
            response = urlopen(self.base_url + path, timeout=5)
        except HTTPError as error:
            response = error
        with response:
            return response.status, response.headers.get_content_type(), response.read().decode()

    def test_serves_hw3_home_page(self):
        status, content_type, body = self.get("/")
        self.assertEqual((status, content_type), (200, "text/html"))
        self.assertIn("金門交通助手", body)

    def test_status_combines_flights_and_weather_into_a_risk_alert(self):
        status, content_type, body = self.get("/api/status")
        self.assertEqual((status, content_type), (200, "application/json"))
        data = json.loads(body)
        self.assertEqual(data["obs"]["visibility_km"], 3)
        self.assertEqual(data["analysis"]["title"], "可能停飛")
        self.assertEqual(data["analysis"]["stats"]["cancelled"], 1)
        self.assertEqual(data["errors"], {})
        self.assertEqual([(f["flight"], f["status"]) for f in data["departures"]],
                         [("AE 1262", "done"), ("B7 8802", "cancelled")])

    def test_weather_includes_kinmen_station(self):
        status, _, body = self.get("/api/weather")
        self.assertEqual(status, 200)
        kinmen = json.loads(body)["airports"]["KNH"]
        self.assertEqual(kinmen["obs"]["station"], "金門")
        self.assertEqual(kinmen["obs"]["temp"], 19)

    def test_ferry_includes_departures_and_arrivals(self):
        day = NOW.date().isoformat()
        status, _, body = self.get(f"/api/ferry?date={day}")
        self.assertEqual(status, 200)
        data = json.loads(body)
        self.assertEqual(data["date"], day)
        routes = {route["route_id"]: route for route in data["routes"]}
        self.assertEqual(routes["KMXM"]["status"], "ok")
        self.assertEqual(routes["KMXM"]["crossing_min"], 35)
        self.assertIn({"time": "09:30", "ship": "新金祥龍"}, routes["KMXM"]["outbound"])
        self.assertTrue(routes["KMXM"]["inbound"])
        self.assertEqual(routes["KMQZ"]["crossing_min"], 70)

    def test_ferry_rejects_invalid_dates(self):
        for query in ["", "?date=2026-02-30", "?date=12%2F10"]:
            with self.subTest(query=query):
                status, content_type, body = self.get(f"/api/ferry{query}")
                self.assertEqual((status, content_type), (400, "application/json"))
                self.assertIn("日期格式", json.loads(body)["error"])

    def test_ferry_rejects_dates_outside_the_supported_range(self):
        for offset in [-1, 91]:
            day = (NOW.date() + timedelta(days=offset)).isoformat()
            with self.subTest(day=day):
                status, _, body = self.get(f"/api/ferry?date={day}")
                self.assertEqual(status, 400)
                self.assertIn("90 天內", json.loads(body)["error"])

    def test_ferry_reports_an_unpublished_timetable(self):
        day = (NOW.date() + timedelta(days=90)).isoformat()
        status, _, body = self.get(f"/api/ferry?date={day}")
        self.assertEqual(status, 200)
        data = json.loads(body)
        self.assertEqual(data["date"], day)
        self.assertEqual({route["status"] for route in data["routes"]}, {"not_published"})
        self.assertTrue(all(not route["outbound"] for route in data["routes"]))
