"""直接測試 HW3 的資料判斷函式。"""

from datetime import timedelta
import unittest

from hw3_fixture import NOW, hw3


class RiskTests(unittest.TestCase):
    def setUp(self):
        self.today = NOW.date().isoformat()

    def test_visibility_thresholds(self):
        departures = [{"date": self.today, "status": "ontime"}]
        for visibility, expected in [(5, "green"), (1.6, "yellow"), (1.59, "orange")]:
            with self.subTest(visibility=visibility):
                observation = {"visibility_km": visibility, "visibility_desc": str(visibility)}
                result = hw3.analyze(departures, [], observation, [], NOW)
                self.assertEqual(result["level"], expected)

    def test_missing_official_data_is_not_normal(self):
        departures = [{"date": self.today, "status": "ontime"}]
        result = hw3.analyze(departures, [], None, [], NOW)
        self.assertEqual(result["title"], "無法判斷")
        self.assertIn("無法取得能見度，無法確認", result["reasons"])

    def test_active_alert_sets_orange_even_if_visibility_is_missing(self):
        departures = [{"date": self.today, "status": "ontime"}]
        result = hw3.analyze(departures, [], None, [{"headline": "濃霧特報"}], NOW)
        self.assertEqual(result["level"], "orange")
        self.assertIn("氣象署對金門發布濃霧特報", result["reasons"])

    def test_two_cancelled_departures_set_red(self):
        departures = [{"date": self.today, "status": "cancelled"} for _ in range(2)]
        result = hw3.analyze(departures, [], None, [], NOW)
        self.assertEqual(result["level"], "red")
        self.assertEqual(result["stats"]["cancelled"], 2)

    def test_yesterday_cancellation_is_excluded(self):
        yesterday = (NOW.date() - timedelta(days=1)).isoformat()
        departures = [{"date": yesterday, "status": "cancelled"},
                      {"date": self.today, "status": "ontime"}]
        result = hw3.analyze(departures, [], {"visibility_km": 10}, [], NOW)
        self.assertEqual(result["level"], "green")
        self.assertEqual(result["stats"]["departures"], 1)
        self.assertEqual(result["stats"]["cancelled"], 0)

    def test_fog_estimate_uses_weather_and_observations(self):
        cases = [
            ((None, None, None, None, "霧"), "high"),
            ((20, 18.5, 90, 4, "陰"), "high"),
            ((20, 17, 85, 5, "陰"), "medium"),
            ((20, 16, 80, 5, "晴"), "low"),
            ((20, None, 90, 4, "陰"), "unknown"),
        ]
        for inputs, expected in cases:
            with self.subTest(inputs=inputs):
                self.assertEqual(hw3.fog_risk(*inputs), expected)


class FlightTests(unittest.TestCase):
    def test_cancellation_takes_precedence_over_delay(self):
        self.assertEqual(hw3.flight_status("延誤後取消"), "cancelled")

    def test_estimated_time_is_not_reported_as_actual(self):
        flight = hw3.flight_record(
            NOW.date().isoformat(), "B7", "8802", "TSA", "10:00", "10:30", "", "延誤，預計10:30"
        )
        self.assertEqual(flight["status"], "delayed")
        self.assertEqual(flight["estimated"], "10:30")
        self.assertEqual(flight["actual"], "")
