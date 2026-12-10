"""透過真實 HTTP 請求測試 HW3 的網頁和 API。"""

from contextlib import ExitStack, contextmanager
from datetime import timedelta
import json
from threading import Thread
import unittest
from urllib.error import HTTPError
from urllib.request import urlopen

# 測試伺服器使用固定資料，輸出格式與單元測試共用。
from hw3_fixture import NOW, fixture_server, report_case


class ApiTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # 整組測試共用一台本機伺服器，由作業系統挑選可用的連接埠。
        resources = ExitStack()
        cls.addClassCleanup(resources.close)
        http_server = resources.enter_context(fixture_server())
        # 在背景處理 HTTP 請求，讓測試可以在主執行緒送出請求。
        thread = Thread(target=http_server.serve_forever, daemon=True)
        thread.start()
        # 清理由後往前執行，先停止接收請求，再等待執行緒結束並關閉伺服器。
        cls.addClassCleanup(thread.join)
        cls.addClassCleanup(http_server.shutdown)
        cls.base_url = f"http://127.0.0.1:{http_server.server_port}"

    def get(self, path):
        # 送出本機 GET 請求，最多等五秒。錯誤狀態的回應也要保留給測試比對。
        try:
            response = urlopen(self.base_url + path, timeout=5)
        except HTTPError as error:
            response = error
        # 讀出狀態碼、內容類型和回應文字，讀完就關閉回應。
        with response:
            return response.status, response.headers.get_content_type(), response.read().decode()

    @contextmanager
    def check_response(self, path, scenario, expected):
        # 先取得實際回應，再交給 with 區塊檢查。details 用來收集要顯示的欄位。
        status, content_type, body = self.get(path)
        details = []
        try:
            yield status, content_type, body, details
        finally:
            # 回應無法解析或狀態碼不符時，仍顯示原始內容的一小段供排查。
            actual = "，".join(details) or f"回應開頭 {body[:200]!r}"
            report_case(scenario, f"GET {path}", expected, f"HTTP {status}（{content_type}），{actual}")

    def test_serves_hw3_home_page(self):
        # 檢查根網址是否回傳 HTML，並確認內容有金門交通助手的名稱。
        page_name = "金門交通助手"
        with self.check_response(
            "/", "首頁由 HW3 伺服器提供", f"HTTP 200（text/html），頁面包含「{page_name}」"
        ) as (status, content_type, body, details):
            self.assertEqual((status, content_type), (200, "text/html"))
            details.append(f"頁面包含「{page_name}」：{page_name in body}")
            self.assertIn(page_name, body)

    def test_status_combines_flights_and_weather_into_a_risk_alert(self):
        # 用同一個請求驗證氣象觀測、停飛判斷和兩班離境航班的狀態。
        with self.check_response(
            "/api/status",
            "整理航班和氣象資料後回傳停飛風險",
            "HTTP 200（application/json），能見度 3 公里、可能停飛、取消 1 班、"
            "errors {}，離境為 AE 1262（done）、B7 8802（cancelled）",
        ) as (status, content_type, body, details):
            # 先檢查 HTTP 狀態和內容類型，再把 JSON 文字轉成 Python 資料。
            self.assertEqual((status, content_type), (200, "application/json"))
            data = json.loads(body)
            visibility = data["obs"]["visibility_km"]
            title = data["analysis"]["title"]
            cancelled = data["analysis"]["stats"]["cancelled"]
            # 每班只取航班號和狀態，方便比對清單內容與順序。
            departures = [(flight["flight"], flight["status"]) for flight in data["departures"]]
            details.extend([
                f"能見度 {visibility} 公里", title, f"取消 {cancelled} 班",
                f"errors {data['errors']}", f"離境 {departures}",
            ])
            # 逐欄比對固定資料應算出的結果，也確認回應沒有回報資料處理錯誤。
            self.assertEqual(visibility, 3)
            self.assertEqual(title, "可能停飛")
            self.assertEqual(cancelled, 1)
            self.assertEqual(data["errors"], {})
            self.assertEqual(departures, [("AE 1262", "done"), ("B7 8802", "cancelled")])

    def test_weather_includes_kinmen_station(self):
        # 依機場代碼 KNH 找到天氣觀測，核對測站名稱和氣溫。
        with self.check_response(
            "/api/weather", "金門機場對應金門測站的觀測值", "HTTP 200，KNH 的測站是金門，氣溫 19°C"
        ) as (status, _, body, details):
            self.assertEqual(status, 200)
            observation = json.loads(body)["airports"]["KNH"]["obs"]
            details.append(f"KNH 的測站是{observation['station']}，氣溫 {observation['temp']}°C")
            self.assertEqual(observation["station"], "金門")
            self.assertEqual(observation["temp"], 19)

    def test_ferry_includes_departures_and_arrivals(self):
        # 查詢固定班表所在的日期，讓兩條航線都有可比對的資料。
        day = NOW.date().isoformat()
        with self.check_response(
            f"/api/ferry?date={day}",
            "查詢小三通來回船班與航程",
            f"HTTP 200，日期 {day}，廈門狀態 ok、航程 35 分鐘、去程含 09:30 新金祥龍且有回程，"
            "泉州航程 70 分鐘",
        ) as (status, _, body, details):
            self.assertEqual(status, 200)
            data = json.loads(body)
            # 用航線代碼找廈門和泉州，方便各自核對班次與航程。
            routes = {route["route_id"]: route for route in data["routes"]}
            xiamen = routes["KMXM"]
            details.extend([
                f"日期 {data['date']}", f"廈門狀態 {xiamen['status']}、航程 {xiamen['crossing_min']} 分鐘",
                f"去程 {xiamen['outbound']}", f"回程 {xiamen['inbound']}",
                f"泉州航程 {routes['KMQZ']['crossing_min']} 分鐘",
            ])
            # 廈門航程來自測試用的交通資料，泉州航程則應使用後端預設值。
            self.assertEqual(data["date"], day)
            self.assertEqual(xiamen["status"], "ok")
            self.assertEqual(xiamen["crossing_min"], 35)
            self.assertIn({"time": "09:30", "ship": "新金祥龍"}, xiamen["outbound"])
            self.assertTrue(xiamen["inbound"])
            self.assertEqual(routes["KMQZ"]["crossing_min"], 70)

    def test_ferry_rejects_invalid_dates(self):
        # 分別試缺日期、日曆上不存在的日期，以及解碼後為 12/10 的格式錯誤。
        for query in ["", "?date=2026-02-30", "?date=12%2F10"]:
            with self.subTest(query=query), self.check_response(
                f"/api/ferry{query}",
                "拒絕無效的船班查詢日期",
                "HTTP 400（application/json），錯誤訊息含「日期格式」",
            ) as (status, content_type, body, details):
                # 三組輸入都應回傳 HTTP 400 與可供前端讀取的 JSON 錯誤訊息。
                self.assertEqual((status, content_type), (400, "application/json"))
                error = json.loads(body)["error"]
                details.append(error)
                self.assertIn("日期格式", error)

    def test_ferry_rejects_dates_outside_the_supported_range(self):
        # 日期格式有效，但昨天與第 91 天分別超過查詢區間的兩端。
        for offset in [-1, 91]:
            day = (NOW.date() + timedelta(days=offset)).isoformat()
            with self.subTest(day=day), self.check_response(
                f"/api/ferry?date={day}",
                f"拒絕超出範圍的船班查詢日期（距今天 {offset} 天）",
                "HTTP 400，錯誤訊息含「90 天內」",
            ) as (status, _, body, details):
                self.assertEqual(status, 400)
                error = json.loads(body)["error"]
                details.append(error)
                self.assertIn("90 天內", error)

    def test_ferry_reports_an_unpublished_timetable(self):
        # 第 90 天是允許查詢的上限，測試班表在這個月沒有資料。
        day = (NOW.date() + timedelta(days=90)).isoformat()
        with self.check_response(
            f"/api/ferry?date={day}",
            "第 90 天可查詢，班表未公布時回傳空去程",
            f"HTTP 200，日期 {day}，航線狀態皆為 not_published，去程為空",
        ) as (status, _, body, details):
            self.assertEqual(status, 200)
            data = json.loads(body)
            routes = data["routes"]
            details.append(f"日期 {data['date']}")
            details.extend(f"{route['route_id']} {route['status']}（去程 {route['outbound']}）" for route in routes)
            # 確認回應日期正確，每條航線都標為尚未公布，且去程清單是空的。
            self.assertEqual(data["date"], day)
            self.assertEqual({route["status"] for route in routes}, {"not_published"})
            self.assertTrue(all(not route["outbound"] for route in routes))
