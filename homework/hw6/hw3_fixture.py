"""用固定資料啟動 HW3，供系統測試和瀏覽器測試共用。"""

import argparse
from contextlib import contextmanager
from datetime import datetime
from pathlib import Path
import sys
from unittest.mock import patch


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "hw3"))
import server as hw3


# 固定日期對應測試班表。
NOW = datetime(2026, 12, 10, 8, 0, tzinfo=hw3.TW)


def report_case(scenario, inputs, expected, actual):
    # 沿用 unittest 的輸出位置，讓比較內容和測試結果依序顯示。
    print(
        f"\n  測試　{scenario}\n"
        f"  輸入　{inputs}\n"
        f"  預期　{expected}\n"
        f"  實際　{actual}",
        file=sys.stderr,
        flush=True,
    )


class FixedDatetime(datetime):
    @classmethod
    def now(cls, tz=None):
        return NOW.replace(tzinfo=None) if tz is None else NOW.astimezone(tz)


def airport_flights(kind):
    # 模擬航空站抓到的欄位，讓 HW3 自己整理航班狀態。
    if kind == "dep":
        return [
            {"date": "1210", "airline": "華信", "flight": "1262", "airport": "臺中",
             "sched_dep": "07:30", "act_dep": "07:35", "remark": "離站"},
            {"date": "1210", "airline": "立榮", "flight": "8802", "airport": "臺北",
             "sched_dep": "10:00", "remark": "取消"},
        ]
    if kind == "arr":
        return [
            {"date": "1210", "airline": "華信", "flight": "1261", "airport": "臺北",
             "sched_arr": "08:40", "remark": ""},
        ]
    raise AssertionError(f"測試資料沒有這類航班：{kind}")


def weather_records(dataset, **_params):
    # 保留氣象署資料的欄位，測試會實際走過 HW3 的轉換程式。
    if dataset == "O-A0003-001":
        return {"Station": [{
            "StationId": hw3.KINMEN_STATION,
            "StationName": "金門",
            "ObsTime": {"DateTime": NOW.isoformat()},
            "WeatherElement": {"Weather": "陰", "VisibilityDescription": "3",
                               "AirTemperature": 19, "RelativeHumidity": 88, "WindSpeed": 3},
        }]}
    if dataset == "W-C0033-010":
        return {"info": []}
    if dataset == "F-D0047-085":
        return {"Locations": [{"Location": [{"LocationName": "金湖鎮", "WeatherElement": []}]}]}
    if dataset == "F-C0032-001":
        return {"location": []}
    raise AssertionError(f"測試資料沒有這個氣象資料集：{dataset}")


def transit_records(path, **_params):
    if path != "/v3/Ship/Route":
        raise AssertionError(f"測試資料沒有這個交通端點：{path}")
    return {"Routes": [{"RouteID": "KMXM", "Description": "航程約35分鐘"}]}


def fetch_without_cache(_key, _ttl, fetch):
    return fetch(), {"updated": NOW.isoformat(), "stale": False}


@contextmanager
def fixture_server(port=0):
    # 直接建立 HW3 的伺服器，跳過正式入口的設定載入與背景下載。
    with patch.multiple(
        hw3,
        datetime=FixedDatetime,
        kma_fetch=airport_flights,
        cwa=weather_records,
        tdx=transit_records,
        cached=fetch_without_cache,
    ), patch.object(hw3.ships, "SHIP_DIR", Path(__file__).with_name("fixtures")):
        with hw3.Server(("127.0.0.1", port), hw3.Handler) as http_server:
            yield http_server


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="用固定班表與天氣啟動 HW3")
    parser.add_argument("port", type=int)
    args = parser.parse_args()
    with fixture_server(args.port) as test_server:
        test_server.serve_forever()
