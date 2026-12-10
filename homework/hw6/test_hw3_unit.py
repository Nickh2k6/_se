"""直接測試 HW3 的資料判斷函式。"""

from datetime import timedelta
import unittest

# 共用固定日期、HW3 後端函式和終端機輸出格式。
from hw3_fixture import NOW, hw3, report_case


# 直接呼叫風險判斷函式，逐一驗證燈號、統計和起霧推估。
class RiskTests(unittest.TestCase):
    def setUp(self):
        # 每項測試開始前，把固定時間轉成航班資料使用的日期字串。
        self.today = NOW.date().isoformat()

    def test_visibility_thresholds(self):
        # 航班固定為正常、沒有濃霧特報，只改變能見度，藉此測出燈號門檻。
        departures = [{"date": self.today, "status": "ontime"}]
        for visibility, expected in [(5, "green"), (1.6, "yellow"), (1.59, "orange")]:
            # 每組數值獨立比對，失敗時 unittest 會標出是哪個能見度。
            with self.subTest(visibility=visibility):
                observation = {"visibility_km": visibility, "visibility_desc": str(visibility)}
                result = hw3.analyze(departures, [], observation, [], NOW)
                # 先印出預期和實際燈號，再由 unittest 判定是否通過。
                report_case(
                    "停飛燈號的能見度門檻",
                    f"能見度 {visibility} 公里，今日 1 班正常，無濃霧特報",
                    f"燈號 {expected}",
                    f"燈號 {result['level']}（{result['title']}）",
                )
                self.assertEqual(result["level"], expected)

    def test_missing_official_data_is_not_normal(self):
        # 第三個參數 None 代表沒取得觀測，第四個參數空清單代表沒有濃霧特報。
        departures = [{"date": self.today, "status": "ontime"}]
        result = hw3.analyze(departures, [], None, [], NOW)
        reason = "無法取得能見度，無法確認"
        report_case(
            "缺少能見度時顯示無法判斷",
            "今日 1 班正常，無濃霧特報，能見度缺值",
            f"無法判斷，原因包含「{reason}」",
            f"{result['title']}，原因為{'、'.join(result['reasons'])}",
        )
        # 同時確認分類文字與原因清單，兩者都會影響使用者看到的提示。
        self.assertEqual(result["title"], "無法判斷")
        self.assertIn(reason, result["reasons"])

    def test_active_alert_sets_orange_even_if_visibility_is_missing(self):
        # 同樣缺少觀測資料，但補上一則特報，確認已知警訊仍能觸發橘燈。
        departures = [{"date": self.today, "status": "ontime"}]
        result = hw3.analyze(departures, [], None, [{"headline": "濃霧特報"}], NOW)
        reason = "氣象署對金門發布濃霧特報"
        report_case(
            "濃霧特報優先於能見度缺值",
            "今日 1 班正常，有濃霧特報，能見度缺值",
            f"燈號 orange，原因包含「{reason}」",
            f"燈號 {result['level']}（{result['title']}），原因為{'、'.join(result['reasons'])}",
        )
        self.assertEqual(result["level"], "orange")
        self.assertIn(reason, result["reasons"])

    def test_two_cancelled_departures_set_red(self):
        # 建立兩筆今日取消的離境航班，確認取消計數達到紅燈門檻。
        departures = [{"date": self.today, "status": "cancelled"} for _ in range(2)]
        result = hw3.analyze(departures, [], None, [], NOW)
        report_case(
            "兩班離境航班取消觸發紅燈",
            "今日 2 班離境航班取消，無濃霧特報，能見度缺值",
            "燈號 red，今日取消 2 班",
            f"燈號 {result['level']}（{result['title']}），今日取消 {result['stats']['cancelled']} 班",
        )
        self.assertEqual(result["level"], "red")
        self.assertEqual(result["stats"]["cancelled"], 2)

    def test_yesterday_cancellation_is_excluded(self):
        # 把昨天取消與今天正常的航班放進同一份清單，檢查日期篩選。
        yesterday = (NOW.date() - timedelta(days=1)).isoformat()
        departures = [{"date": yesterday, "status": "cancelled"},
                      {"date": self.today, "status": "ontime"}]
        result = hw3.analyze(departures, [], {"visibility_km": 10}, [], NOW)
        stats = result["stats"]
        report_case(
            "今日統計排除昨天取消的航班",
            f"{yesterday} 取消 1 班，{self.today} 正常 1 班，能見度 10 公里，無濃霧特報",
            "燈號 green，今日離境 1 班、取消 0 班",
            f"燈號 {result['level']}（{result['title']}），"
            f"今日離境 {stats['departures']} 班、取消 {stats['cancelled']} 班",
        )
        # 今日統計應只有一班離境、零班取消，因此在能見度正常時顯示綠燈。
        self.assertEqual(result["level"], "green")
        self.assertEqual(stats["departures"], 1)
        self.assertEqual(stats["cancelled"], 0)

    def test_fog_estimate_uses_weather_and_observations(self):
        # 每組輸入依序是氣溫、露點、濕度、風速和天氣，再附上預期的風險代碼。
        cases = [
            ((None, None, None, None, "霧"), "high"),
            ((20, 18.5, 90, 4, "陰"), "high"),
            ((20, 17, 85, 5, "陰"), "medium"),
            ((20, 16, 80, 5, "晴"), "low"),
            ((20, None, 90, 4, "陰"), "unknown"),
        ]
        # 把整組觀測傳給 fog_risk，並逐組印出條件與回傳值。
        for inputs, expected in cases:
            with self.subTest(inputs=inputs):
                temp, dew, humidity, wind, weather = inputs
                actual = hw3.fog_risk(*inputs)
                report_case(
                    "起霧風險推估",
                    f"氣溫（°C）{temp}、露點（°C）{dew}、濕度（%）{humidity}、"
                    f"風速（公尺／秒）{wind}、天氣「{weather}」",
                    f"風險 {expected}",
                    f"風險 {actual}",
                )
                self.assertEqual(actual, expected)


# 驗證航空站的原始備註如何轉成航班狀態和時間欄位。
class FlightTests(unittest.TestCase):
    def test_cancellation_takes_precedence_over_delay(self):
        # 同一則備註有延誤和取消兩個訊息，預期最後的狀態是取消。
        remark = "延誤後取消"
        actual = hw3.flight_status(remark)
        report_case(
            "取消狀態優先於延誤",
            f"航班備註「{remark}」",
            "狀態 cancelled（取消）",
            f"狀態 {actual}",
        )
        self.assertEqual(actual, "cancelled")

    def test_estimated_time_is_not_reported_as_actual(self):
        # 模擬延誤航班的原始實際時間已填值，同一時間也出現在預計起飛備註。
        flight = hw3.flight_record(
            NOW.date().isoformat(), "B7", "8802", "TSA", "10:00", "10:30", "", "延誤，預計10:30"
        )
        report_case(
            "從延誤備註取出預計時間",
            "B7 8802 表定 10:00，原始實際時間 10:30，原始預計時間為空，備註「延誤，預計10:30」",
            "狀態 delayed，預計 10:30，實際時間為空字串 ''",
            f"狀態 {flight['status']}，預計 {flight['estimated']}，實際時間 {flight['actual']!r}",
        )
        # 比對狀態和兩種時間欄位，確認預計時間已擷取，實際時間已清空。
        self.assertEqual(flight["status"], "delayed")
        self.assertEqual(flight["estimated"], "10:30")
        self.assertEqual(flight["actual"], "")
