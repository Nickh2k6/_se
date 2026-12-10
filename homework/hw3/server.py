#!/usr/bin/env python3
"""金門交通助手 後端

只用 Python 標準函式庫。負責：
- 管理 TDX 的 OAuth token，代理 TDX（航班、公車、船班航線）與中央氣象署 API
- 快取（記憶體 + cache/ 目錄），避免撞到 TDX 的限流；API 失敗時回傳舊資料
- 綜合航班狀態、能見度、濃霧特報、預報，算出停飛風險燈號

用法：python3 server.py [port]
"""
import gzip
import html
import json
import math
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

import ships

ROOT = os.path.dirname(os.path.abspath(__file__))
CACHE_DIR = os.path.join(ROOT, "cache")
DATA_DIR = os.path.join(ROOT, "data")
TW = timezone(timedelta(hours=8))

TDX_TOKEN_URL = "https://tdx.transportdata.tw/auth/realms/TDXConnect/protocol/openid-connect/token"
TDX_BASE = "https://tdx.transportdata.tw/api/basic"
CWA_BASE = "https://opendata.cwa.gov.tw/api/v1/rest/datastore"

KINMEN_STATION = "467110"   # 氣象署金門站（金城鎮）
AIRPORT_TOWN = "金湖鎮"      # 尚義機場所在鄉鎮，用它的預報

AIRPORTS = {
    "KNH": "金門", "TSA": "臺北松山", "TPE": "桃園", "RMQ": "臺中", "KHH": "高雄",
    "TNN": "臺南", "CYI": "嘉義", "MZG": "澎湖", "LZN": "馬祖南竿", "MFK": "馬祖北竿",
    "HUN": "花蓮", "TTT": "臺東", "PIF": "屏東",
}
AIRLINES = {"AE": "華信航空", "B7": "立榮航空", "DA": "德安航空", "CI": "中華航空", "BR": "長榮航空"}

# 各資料快取秒數
TTL = {"dep": 120, "arr": 120, "obs": 600, "fog": 600, "fcst": 1800, "bus_eta": 60,
       "bus_routes": 86400, "ship_routes": 86400, "airport_obs": 600, "county_fcst": 1800,
       "air_sched": 6 * 3600}
# API 失敗時，舊資料最多還能用多久（秒）。超過就當成抓不到，免得拿好幾天前的天氣判斷今天
MAX_STALE = {"dep": 1800, "arr": 1800, "kma_dep": 1800, "kma_arr": 1800,
             "obs": 3600, "fog": 3600, "fcst": 6 * 3600, "bus_eta": 300, "ship_routes": 7 * 86400,
             "airport_obs": 3600, "county_fcst": 6 * 3600, "air_sched": 7 * 86400,
             "kinmen_places": 30 * 86400, "kinmen_spots": 30 * 86400}


# ---------- 設定 ----------

def load_env():
    path = os.path.join(ROOT, ".env")
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line and not line.startswith("#") and "=" in line:
                    k, v = line.split("=", 1)
                    os.environ.setdefault(k.strip(), v.strip())


# ---------- HTTP 與快取 ----------

def http_json(url, headers=None, data=None):
    req = urllib.request.Request(url, data=data, headers={
        "Accept-Encoding": "gzip", "User-Agent": "kinmen-trip-helper/1.0", **(headers or {})})
    with urllib.request.urlopen(req, timeout=20) as resp:
        raw = resp.read()
        if resp.headers.get("Content-Encoding") == "gzip":
            raw = gzip.decompress(raw)
    return json.loads(raw)


_cache = {}
_cache_lock = threading.Lock()


def cached(key, ttl, fetch):
    """回傳 (data, meta)。過期就重抓；重抓失敗則回傳舊資料並標示 stale。

    舊資料超過 MAX_STALE 的期限就不再使用，直接把錯誤丟出去。
    """
    with _cache_lock:
        entry = _cache.get(key)
        if entry is None:
            path = os.path.join(CACHE_DIR, key + ".json")
            if os.path.exists(path):
                with open(path, encoding="utf-8") as f:
                    entry = _cache[key] = json.load(f)
    if entry and time.time() - entry["ts"] < ttl:
        return entry["data"], {"updated": entry["ts"], "stale": False}
    try:
        data = fetch()
    except Exception as e:  # 網路錯誤、限流、金鑰錯誤都走這裡
        # 舊資料還在期限內才拿來用；太舊的寧可顯示「抓不到」
        if entry and time.time() - entry["ts"] < MAX_STALE.get(key, 3600):
            return entry["data"], {"updated": entry["ts"], "stale": True, "error": str(e)}
        raise
    entry = {"ts": time.time(), "data": data}
    with _cache_lock:
        _cache[key] = entry
        os.makedirs(CACHE_DIR, exist_ok=True)
        with open(os.path.join(CACHE_DIR, key + ".json"), "w", encoding="utf-8") as f:
            json.dump(entry, f, ensure_ascii=False)
    return data, {"updated": entry["ts"], "stale": False}


# ---------- TDX ----------

_tdx_lock = threading.Lock()
_tdx_token = {"value": None, "exp": 0}
_tdx_last_call = [0.0]


def tdx_token():
    if _tdx_token["value"] and time.time() < _tdx_token["exp"] - 60:
        return _tdx_token["value"]
    body = urllib.parse.urlencode({
        "grant_type": "client_credentials",
        "client_id": os.environ["TDX_CLIENT_ID"],
        "client_secret": os.environ["TDX_CLIENT_SECRET"],
    }).encode()
    d = http_json(TDX_TOKEN_URL, {"Content-Type": "application/x-www-form-urlencoded"}, body)
    _tdx_token.update(value=d["access_token"], exp=time.time() + d.get("expires_in", 3600))
    return _tdx_token["value"]


def tdx(path, **params):
    params.setdefault("$format", "JSON")
    return tdx_get(f"{TDX_BASE}{path}?{urllib.parse.urlencode(params)}")


def tdx_get(url):
    """對 TDX 發請求（任何網址都走這裡，才能一起排隊、避開限流）。"""
    with _tdx_lock:  # TDX 限流很嚴，所有請求排隊、間隔至少 1.5 秒
        wait = 1.5 - (time.time() - _tdx_last_call[0])
        if wait > 0:
            time.sleep(wait)
        try:
            return http_json(url, {"Authorization": "Bearer " + tdx_token()})
        except urllib.error.HTTPError as e:
            raise RuntimeError(f"TDX {e.code}（{'限流' if e.code == 429 else e.reason}）") from None
        finally:
            _tdx_last_call[0] = time.time()


def cwa(dataset, **params):
    params["Authorization"] = os.environ["CWA_API_KEY"]
    url = f"{CWA_BASE}/{dataset}?{urllib.parse.urlencode(params, doseq=True)}"
    d = http_json(url)
    if d.get("success") != "true":
        raise RuntimeError("氣象署 API 回傳失敗")
    return d["records"]


# ---------- 資料整理 ----------

def flight_status(remark):
    """把 FIDS 的備註轉成狀態代碼。"""
    r = remark or ""
    if "取消" in r:
        return "cancelled"
    if "延" in r:
        return "delayed"
    if any(k in r for k in ("已飛", "出發", "離站", "抵達", "已到")):
        return "done"
    if "更改" in r:
        return "changed"
    if any(k in r for k in ("檢查", "安檢", "登機", "報到")):
        return "boarding"
    return "ontime"


# 備註用語不直覺，統一成好懂的說法（TDX 的「檢查」就是官網的「安檢」）
REMARK_LABEL = {"檢查": "安檢中", "安檢": "安檢中", "已飛": "已起飛", "出發": "已起飛", "離站": "已起飛"}


def flight_record(date, airline, number, airport, sched, actual, est, remark, gate="", booking=None):
    status = flight_status(remark)
    m = re.search(r"預計(?:到站)?(\d{1,2}:\d{2})", remark)
    if m:
        est = m.group(1)
    # TDX 和官網都會在還沒起飛／抵達的航班填「實際時間」（其實是預估），只在已完成時才採用
    if status != "done":
        actual = ""
    return {
        "date": date, "flight": f"{airline} {number}".strip(),
        "airline": AIRLINES.get(airline, airline),
        "airport": airport, "airport_name": AIRPORTS.get(airport, airport),
        "scheduled": sched, "actual": actual, "estimated": est if est != sched else "",
        "gate": gate, "remark": remark, "label": REMARK_LABEL.get(remark, remark),
        "status": status, "booking": booking,
    }


def normalize_flights(rows, kind):
    """TDX FIDS → 統一格式。"""
    out = []
    for f in rows:
        d = "Departure" if kind == "dep" else "Arrival"
        out.append(flight_record(
            f.get("FlightDate"), f.get("AirlineID", ""), f.get("FlightNumber", ""),
            f["ArrivalAirportID"] if kind == "dep" else f["DepartureAirportID"],
            f.get(f"Schedule{d}Time", "")[11:16], f.get(f"Actual{d}Time", "")[11:16],
            f.get(f"Estimated{d}Time", "")[11:16], f.get(f"{d}Remark", ""), gate=f.get("Gate", "")))
    out.sort(key=lambda x: (x["date"] or "", x["scheduled"]))
    return out


# ---------- 金門航空站官網 ----------

KMA_URL = {"dep": "https://www.kma.gov.tw/main/MoreDeparture.aspx",
           "arr": "https://www.kma.gov.tw/main/MoreArrival.aspx"}
# 用表頭的中文找欄位，官網調整欄位順序也不會抓錯
KMA_COLS = {"date": "日期", "airline": "航空公司", "flight": "班次", "airport": "機場",
            "sched_dep": "預計起飛", "act_dep": "實際起飛", "sched_arr": "預計到站",
            "act_arr": "實際到站", "remark": "備註", "booking": "訂位"}
KMA_AIRLINES = {"華信": "AE", "立榮": "B7", "德安": "DA"}
KMA_AIRPORTS = {"臺北": "TSA", "台北": "TSA", "桃園": "TPE", "臺中": "RMQ", "台中": "RMQ", "嘉義": "CYI",
                "臺南": "TNN", "台南": "TNN", "高雄": "KHH", "澎湖": "MZG", "屏東": "PIF",
                "花蓮": "HUN", "臺東": "TTT", "台東": "TTT"}


def kma_fetch(kind):
    """抓官網的當日即時班表，回傳 [{欄位: 文字}]。表格格式不對就丟例外，改用 TDX。"""
    req = urllib.request.Request(KMA_URL[kind], headers={"User-Agent": "Mozilla/5.0 kinmen-trip-helper"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        page = resp.read().decode("utf-8", "ignore")
    page = page[page.find('class="TableList"'):]
    rows = [[" ".join(html.unescape(re.sub(r"<[^>]+>", " ", c)).split())
             for c in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>", r, re.S)]
            for r in re.findall(r"<tr[^>]*>(.*?)</tr>", page, re.S)]
    if not rows:
        raise ValueError("官網找不到航班表格")
    head = [h.split(" ")[0] for h in rows[0]]
    idx = {k: i for k, kw in KMA_COLS.items() for i, h in enumerate(head) if kw in h}
    sched = "sched_dep" if kind == "dep" else "sched_arr"
    if not {"date", "airline", "flight", "airport", sched, "remark"} <= idx.keys():
        raise ValueError("官網航班表格式改變")
    return [{k: r[i] for k, i in idx.items()} for r in rows[1:] if len(r) == len(head)]


def normalize_kma(rows, kind, now):
    cn = lambda s: (re.match(r"[一-鿿]+", s or "") or [""])[0]  # 「臺北Taipei」→「臺北」
    out = []
    for r in rows:
        mm, dd = int(r["date"][:2]), int(r["date"][2:4])
        year = now.year - 1 if mm - now.month > 6 else now.year + 1 if now.month - mm > 6 else now.year
        remark = re.sub(r"[A-Za-z][A-Za-z .]*$", "", r["remark"]).strip()  # 「離站DEPARTED」→「離站」
        airline = KMA_AIRLINES.get(cn(r["airline"]), cn(r["airline"]))
        airport = KMA_AIRPORTS.get(cn(r["airport"]), cn(r["airport"]))
        if kind == "dep":
            sched, actual = r.get("sched_dep", ""), r.get("act_dep", "")
        else:
            sched, actual = r.get("sched_arr", ""), r.get("act_arr", "")
        out.append(flight_record(f"{year}-{mm:02d}-{dd:02d}", airline, r["flight"], airport,
                                 sched, actual, "", remark, booking=r.get("booking") or None))
    out.sort(key=lambda x: (x["date"], x["scheduled"]))
    return out


def get_flights(kind, now, errors):
    """先用金門航空站官網；抓不到、格式改變或只剩舊資料時改用 TDX。回傳 (航班, meta)。

    兩邊都只剩舊資料（或 TDX 也失敗）時，退回去用官網的舊資料。
    """
    kma = None  # 官網的舊資料，TDX 也不能用時才拿出來
    try:
        rows, meta = cached("kma_" + kind, TTL[kind], lambda: kma_fetch(kind))
        if not rows:
            raise ValueError("官網沒有航班資料")
        kma = normalize_kma(rows, kind, now), {**meta, "source": "金門航空站"}
        if not meta["stale"]:
            return kma  # 官網的新資料，直接用
        kma_error = meta["error"]
    except Exception as e:
        kma_error = str(e)

    # 官網不能用（或只剩舊資料）→ 改試 TDX
    path = "/v2/Air/FIDS/Airport/" + ("Departure" if kind == "dep" else "Arrival") + "/KNH"
    name = "departures" if kind == "dep" else "arrivals"
    try:
        rows, meta = cached(kind, TTL[kind], lambda: tdx(path))
        flights = normalize_flights(rows or [], kind)
    except Exception as e:
        if kma:
            return kma
        errors[name] = str(e)
        return [], None
    if meta["stale"] and kma:  # 兩邊都是舊資料，以官網為主
        return kma
    return flights, {**meta, "source": "TDX", "fallback_reason": kma_error}


def parse_visibility(desc):
    """'>30'、'5'、'<0.1' → 公里數（float），無法解析回傳 None。"""
    m = re.search(r"[\d.]+", desc or "")
    return float(m.group()) if m else None


def summarize_obs(records):
    return summarize_station(records["Station"][0])


def summarize_station(st):
    """把氣象署一個測站的觀測整理成前端要的格式（金門和各航點共用）。"""
    w = st["WeatherElement"]
    return {
        "station": st["StationName"], "time": st["ObsTime"]["DateTime"],
        "weather": w.get("Weather"), "visibility_desc": w.get("VisibilityDescription"),
        "visibility_km": parse_visibility(w.get("VisibilityDescription")),
        "temp": w.get("AirTemperature"), "humidity": w.get("RelativeHumidity"),
        "wind": w.get("WindSpeed"),
    }


def summarize_county_forecast(records):
    """氣象署縣市 36 小時預報（F-C0032-001）→ {縣市: [{start, end, wx, pop, min_t, max_t}, ...]}。"""
    names = {"Wx": "wx", "PoP": "pop", "MinT": "min_t", "MaxT": "max_t"}
    out = {}
    for loc in records["location"]:
        slots = {}  # 以時段開始時間為鍵，把天氣、降雨機率、溫度合在一起
        for e in loc["weatherElement"]:
            key = names.get(e["elementName"])
            if not key:
                continue
            for t in e["time"]:
                slot = slots.setdefault(t["startTime"], {"start": t["startTime"], "end": t["endTime"]})
                slot[key] = t["parameter"]["parameterName"]
        out[loc["locationName"]] = [slots[k] for k in sorted(slots)]
    return out


def kinmen_fog_alerts(records, now):
    out = []
    for i in records.get("info", []):
        areas = [a.get("areaDesc", "") for a in i.get("area", [])]
        if not any("金門" in a for a in areas) and "金門" not in i.get("description", ""):
            continue
        if datetime.fromisoformat(i["expires"]) < now:
            continue
        out.append({"headline": i.get("headline"), "description": i.get("description"),
                    "effective": i.get("effective"), "expires": i.get("expires"), "web": i.get("web")})
    return out


def fog_risk(temp, dew, rh, wind, weather):
    """以露點差、濕度、風速推估起霧可能（推估，非官方）。"""
    if weather and "霧" in weather:
        return "high"
    try:
        spread, rh, wind = float(temp) - float(dew), float(rh), float(wind)
    except (TypeError, ValueError):
        return "unknown"
    if spread <= 1.5 and rh >= 90 and wind <= 4:
        return "high"
    if spread <= 3 and rh >= 85:
        return "medium"
    return "low"


def summarize_forecast(records, now):
    loc = records["Locations"][0]["Location"][0]
    by_time = {}
    for e in loc["WeatherElement"]:
        for t in e["Time"]:
            key = t.get("DataTime") or t.get("StartTime")
            by_time.setdefault(key, {}).update(t["ElementValue"][0])
    slots = []
    weather = wind = None
    for key in sorted(by_time):
        v = by_time[key]
        # 天氣現象、風速不是每小時都有，沿用上一筆
        weather = v.get("Weather", weather)
        wind = v.get("WindSpeed", wind)
        if "Temperature" not in v or datetime.fromisoformat(key) < now - timedelta(hours=1):
            continue
        slots.append({
            "time": key, "temp": v.get("Temperature"), "dew": v.get("DewPoint"),
            "humidity": v.get("RelativeHumidity"), "wind": wind, "weather": weather,
            "fog": fog_risk(v.get("Temperature"), v.get("DewPoint"), v.get("RelativeHumidity"), wind, weather),
        })
    return {"town": loc["LocationName"], "slots": slots[:24]}


def analyze(dep, arr, obs, alerts, now):
    """停飛風險燈號。只依官方資料觸發：濃霧特報、能見度、航班取消。

    起霧推估、延誤不列入警告（推估只畫在時間軸上參考，延誤只顯示在統計）。
    三項官方資料只要有一項抓不到又沒有其他警訊，就給灰燈「無法判斷」，不給綠燈。
    """
    today = now.strftime("%Y-%m-%d")
    todays = [f for f in dep if f["date"] == today]
    count = lambda s: sum(1 for f in todays if f["status"] == s)
    cancelled = count("cancelled")
    arr_cancelled = sum(1 for f in arr if f["date"] == today and f["status"] == "cancelled")
    vis = obs.get("visibility_km") if obs else None
    low_vis, poor_vis = vis is not None and vis < 1.6, vis is not None and vis < 5

    # 三項官方資料有沒有確實拿到；只要有一項抓不到，就不能說「正常」
    unknown = []
    if alerts is None:
        unknown.append("無法取得濃霧特報，無法確認")
    if vis is None:
        unknown.append("無法取得能見度，無法確認")
    if not todays:
        unknown.append("無法取得今天的航班資料，無法確認")

    reasons = []
    if alerts:
        reasons.append("氣象署對金門發布濃霧特報")
    if poor_vis:
        reasons.append(f"金門目前能見度 {obs['visibility_desc']} 公里" + ("，低於起降標準參考值 1.6 公里" if low_vis else ""))
    if cancelled:
        reasons.append(f"今天已有 {cancelled} 班離境航班取消")
    if arr_cancelled:
        reasons.append(f"{arr_cancelled} 班飛往金門的航班取消（飛機沒來，回程也會受影響）")
    if cancelled:  # 有取消時說明其他班的情況，避免誤以為整座機場都停飛
        remaining = sum(1 for f in todays if f["status"] not in ("cancelled", "done"))
        reasons.append(f"其餘 {remaining} 班離境航班目前未取消，各班狀態請看下方航班表" if remaining
                       else "今天剩下的離境航班都已取消")

    # 紅燈標題寫出實際取消幾班，不寫「停飛中」，以免誤以為所有航班都停飛
    if cancelled >= 2 or (cancelled and low_vis):
        level, title = "red", f"已有 {cancelled} 班取消"
    elif low_vis or alerts or cancelled or arr_cancelled:
        level, title = "orange", "可能停飛"
    elif poor_vis:
        level, title = "yellow", "請留意"
    elif unknown:  # 沒有警訊，但資料不齊，不能當成正常
        level, title = "gray", "無法判斷"
    else:
        level, title = "green", "正常"

    advice = {
        "green": ["目前沒有濃霧特報、能見度良好、也沒有航班取消，照原計畫出發即可。"],
        "gray": ["部分官方資料暫時抓不到，無法判斷今天是否會停飛。",
                 "出發前請直接到航空公司或金門航空站官網確認航班狀態。"],
        "yellow": ["能見度偏低，出發前再確認一次航班狀態。"],
        "orange": ["盡快聯繫航空公司確認，或先登記後面航班的候補。",
                   "若有台胞證，可評估小三通到廈門再飛臺灣的替代路線。",
                   "隨時留意下方航班狀態變化。"],
        "red": ["已有航班取消：立刻向航空公司辦理改票或候補，霧散後通常會加開班次。",
                "趕時間的話可考慮小三通（水頭碼頭 → 廈門五通）再從廈門轉機飛臺灣，需台胞證。",
                "下方有前往水頭碼頭、機場的公車資訊。"],
    }[level]
    if not reasons:  # 沒有任何警訊：逐項說明確認了什麼、哪些沒抓到（沒抓到不能當成正常）
        reasons = ["沒有濃霧特報" if alerts is not None else "無法取得濃霧特報，無法確認",
                   "能見度正常" if vis is not None else "無法取得能見度，無法確認",
                   "今天沒有航班取消" if todays else "無法取得今天的航班資料，無法確認"]
    else:  # 有警訊時，也讓使用者知道哪些資料沒抓到
        reasons += unknown
    return {"level": level, "title": title, "reasons": reasons,
            "advice": advice,
            "stats": {"departures": len(todays), "cancelled": cancelled, "delayed": count("delayed"),
                      "done": count("done"), "arr_cancelled": arr_cancelled}}


# ---------- API ----------

def safe(name, fn, errors):
    try:
        return fn()
    except Exception as e:
        errors[name] = str(e)
        return None, None


def parse_or_none(name, fn, data, meta, errors):
    """把 API 原始資料整理成前端要的格式。

    格式不如預期（少欄位、空陣列）時，只讓這一項變成「抓不到」，不讓整個 /api/status 壞掉。
    """
    if not data:
        return None
    try:
        return fn(data)
    except Exception as e:
        errors[name] = f"資料格式無法解析（{e!r}）"
        meta[name] = None
        return None


def api_status():
    now = datetime.now(TW)

    errors, meta = {}, {}
    dep, meta["departures"] = get_flights("dep", now, errors)
    arr, meta["arrivals"] = get_flights("arr", now, errors)
    obs, meta["obs"] = safe("obs", lambda: cached(
        "obs", TTL["obs"], lambda: cwa("O-A0003-001", StationId=KINMEN_STATION)), errors)
    fog, meta["fog_alerts"] = safe("fog_alerts", lambda: cached(
        "fog", TTL["fog"], lambda: cwa("W-C0033-010")), errors)
    fc, meta["forecast"] = safe("forecast", lambda: cached(
        "fcst", TTL["fcst"], lambda: cwa("F-D0047-085", LocationName=AIRPORT_TOWN)), errors)

    # 整理資料；alerts 是 None＝抓不到，[]＝確定沒有
    obs = parse_or_none("obs", summarize_obs, obs, meta, errors)
    alerts = parse_or_none("fog_alerts", lambda r: kinmen_fog_alerts(r, now), fog, meta, errors)
    fcst = parse_or_none("forecast", lambda r: summarize_forecast(r, now), fc, meta, errors)
    for k in list(errors):
        if meta.get(k) is None:
            meta.pop(k, None)
    for k, m in meta.items():  # 有舊資料可用時，把錯誤一併告訴前端
        if m and m.get("error"):
            errors[k] = m["error"]
    return {"now": now.isoformat(), "analysis": analyze(dep, arr, obs, alerts, now),
            "departures": dep, "arrivals": arr, "obs": obs, "fog_alerts": alerts,
            "forecast": fcst, "meta": meta, "errors": errors}


def load_alternatives():
    with open(os.path.join(DATA_DIR, "alternatives.json"), encoding="utf-8") as f:
        return json.load(f)


def add_ship_schedules(alt, now):
    """把航港局船班表（ships.py 下載的）裡今天的班次放進替代方案。"""
    for s in alt["ships"]:
        today, month = ships.today_schedule(s["route_id"], now)
        s["departures"] = (today or {}).get("outbound", [])
        s["phones"] = (month or {}).get("phones", [])
        s["pdf"] = (month or {}).get("pdf")
        s["schedule_loaded"] = month is not None


# 小三通航程（分鐘）：TDX 航線說明寫「航程約30分鐘」「航程70分鐘」，抓不到時用這個
CROSSING_MIN = {"KMXM": 30, "KMQZ": 70}


def api_ferry(query):
    """/api/ferry?date=YYYY-MM-DD → 那天小三通兩條航線的去程（金門出發）、回程（回金門）船班。

    船班來自航港局每月公告的 PDF（ships.py 解析）；航程、票價來自 TDX。
    """
    try:
        day = datetime.strptime(query.get("date", ""), "%Y-%m-%d").date()
    except ValueError:
        raise ValueError("日期格式應為 YYYY-MM-DD") from None
    today = datetime.now(TW).date()
    if not today <= day <= today + timedelta(days=90):
        raise ValueError("只能查今天到 90 天內的船班")
    alt = load_alternatives()
    errors = {}
    routes, _ = safe("ship_routes", lambda: cached(
        "ship_routes", TTL["ship_routes"], lambda: tdx("/v3/Ship/Route")), errors)
    tdx_routes = {r["RouteID"]: r for r in (routes or {}).get("Routes", [])}
    out = []
    for s in alt["ships"]:
        rid = s["route_id"]
        sched, month = ships.day_schedule(rid, day)
        r = tdx_routes.get(rid) or {}
        m = re.search(r"航程約?\s*(\d+)\s*分", r.get("Description") or "")
        if month is None:
            status = "not_published"   # 航港局還沒公布那個月
        elif sched is None:
            status = "irregular"       # 那天有停航或加班船，表格對不上，請看原始 PDF
        else:
            status = "ok"
        out.append({
            "route_id": rid, "name": s["name"], "pier": s["pier"], "port": s["port"],
            "requires": s.get("requires"), "then": s.get("then"),
            "crossing_min": int(m.group(1)) if m else CROSSING_MIN.get(rid),
            "price": (r.get("TicketPriceDescription") or {}).get("Zh_tw"),
            "status": status,
            "outbound": (sched or {}).get("outbound", []),   # 金門（水頭）開船時間
            "inbound": (sched or {}).get("inbound", []),     # 對岸開回金門的開船時間
            "phones": (month or {}).get("phones", []), "pdf": (month or {}).get("pdf"),
            # 船班表是哪個月的公告、什麼時候下載的（前端顯示資料來源與時間）
            "month": (month or {}).get("month"), "fetched": (month or {}).get("fetched"),
        })
    return {"date": day.isoformat(), "routes": out, "errors": errors}


def api_alternatives():
    """替代方案：小三通（航港局船班表 + TDX 航線票價），也附上地圖用的機場、碼頭座標。"""
    alt = load_alternatives()
    errors = {}
    add_ship_schedules(alt, datetime.now(TW))

    routes, _ = safe("ship_routes", lambda: cached(
        "ship_routes", TTL["ship_routes"], lambda: tdx("/v3/Ship/Route")), errors)
    tdx_routes = {r["RouteID"]: r for r in (routes or {}).get("Routes", [])}
    for s in alt["ships"]:
        r = tdx_routes.get(s["route_id"])
        if r:
            s["tdx_description"] = r.get("Description")
            s["tdx_price"] = (r.get("TicketPriceDescription") or {}).get("Zh_tw")

    alt["errors"] = errors
    return alt


def api_weather():
    """各航點的即時天氣（氣象署局屬測站）與縣市 36 小時預報，地圖點航點時顯示。"""
    airports = load_alternatives()["airports"]
    errors = {}
    stations = sorted({a["station"] for a in airports.values() if a.get("station")})
    counties = sorted({a["county"] for a in airports.values() if a.get("county")})
    obs, obs_meta = safe("airport_obs", lambda: cached(
        "airport_obs", TTL["airport_obs"], lambda: cwa("O-A0003-001", StationId=stations)), errors)
    fc, fc_meta = safe("county_fcst", lambda: cached(
        "county_fcst", TTL["county_fcst"], lambda: cwa("F-C0032-001", locationName=counties)), errors)

    # 個別測站格式不對時只略過那一站，不讓整個 API 壞掉
    by_station = {}
    for st in (obs or {}).get("Station", []):
        try:
            by_station[st["StationId"]] = summarize_station(st)
        except (KeyError, IndexError, TypeError):
            pass
    by_county = parse_or_none("county_fcst", summarize_county_forecast, fc, {}, errors) or {}
    for m in (obs_meta, fc_meta):  # 有舊資料可用時，把錯誤一併告訴前端
        if m and m.get("error"):
            errors.setdefault("weather", m["error"])

    out = {}
    for code, a in airports.items():
        out[code] = {"obs": by_station.get(a.get("station")), "county": a.get("county"),
                     "forecast": by_county.get(a.get("county"), [])}
    # updated：觀測資料取得時間；forecast_updated：預報取得時間；stale：有一項是重抓失敗後沿用的舊資料
    return {"airports": out, "errors": errors,
            "updated": (obs_meta or {}).get("updated"),
            "forecast_updated": (fc_meta or {}).get("updated"),
            "stale": any(m and m.get("stale") for m in (obs_meta, fc_meta))}


# ---------- 降落後的路線規劃（TDX MaaS 路線規劃） ----------

ROUTING_URL = "https://tdx.transportdata.tw/api/maas/routing"
ROUTE_TTL = 600            # 同樣的起訖點和出發時間，10 分鐘內直接用上次的結果
# 起點、終點兩端最多各步行幾分鐘：15 和 30 分鐘各查一次再合併。
# 只用 30 分鐘，TDX 偏好「走 25 分鐘到遠處站牌、坐一班車不用轉乘」，不給「附近站牌上車再轉乘」；
# 只用 15 分鐘，地點離站牌遠、或那個時段附近站牌剛好沒車時會查不到。兩種都列出來，讓使用者比較步行時間
WALK_LIMITS_MIN = (15, 30)
ROUTE_MAX = 4              # 合併後最多列幾種走法
_route_cache = {}          # 只放記憶體：(起點, 終點, 出發時間) → (查詢時間, 結果)
TDX_CITIES = {"Taipei", "NewTaipei", "Taichung", "Tainan", "Kaohsiung", "KinmenCounty"}


def parse_point(text):
    """'24.25,120.60' → (24.25, 120.60)；只接受臺灣、金門、馬祖附近的座標。"""
    try:
        lat, lng = (float(x) for x in text.split(","))
    except (AttributeError, ValueError):
        raise ValueError("座標格式應為「緯度,經度」") from None
    if not (21 <= lat <= 27 and 117 <= lng <= 123):
        raise ValueError("座標不在臺灣、金門、馬祖範圍內")
    return round(lat, 4), round(lng, 4)


def place_of(p):
    """TDX 回傳的地點 → {name, lat, lng, time}。"""
    loc = p["place"].get("location", {})
    return {"name": p["place"].get("name", ""), "lat": loc.get("lat"), "lng": loc.get("lng"),
            "time": (p.get("time") or "")[11:16]}


def summarize_route(r):
    """TDX 的一種走法 → 前端好用的格式：總時間、轉乘次數、票價、每一段。"""
    legs, fare = [], 0
    for s in r["sections"]:
        t = s.get("transport", {})
        leg = {"type": s["type"], "mode": t.get("mode", s["type"]),
               "from": place_of(s["departure"]), "to": place_of(s["arrival"]),
               "minutes": round(s.get("travelSummary", {}).get("duration", 0) / 60),
               "meters": round(s.get("travelSummary", {}).get("length", 0))}
        if s["type"] == "transit":
            leg.update(name=t.get("shortName") or t.get("name", ""), long_name=t.get("longName", ""),
                       headsign=t.get("headsign", ""), fare=t.get("fare"),
                       # 客運業者代碼開頭是縣市（例如 KIN_0807＝金門），查公車路線形狀要用
                       city=AGENCY_CITY.get((s.get("agency") or {}).get("agency_id", "")[:3]))
            fare += t.get("fare") or 0
            # 經過的站：畫地圖用（TDX 沒有給路線形狀，就用站點連線）
            mids = [place_of(m["departure"]) for m in s.get("intermediateStops", [])]
            leg["stops"] = [[p["lat"], p["lng"]] for p in [leg["from"], *mids, leg["to"]] if p["lat"] is not None]
            leg["stop_count"] = len(mids) + 1
        legs.append(leg)
    return {"start": r["start_time"][11:16], "end": r["end_time"][11:16], "date": r["start_time"][:10],
            "minutes": round(r["travel_time"] / 60), "transfers": r.get("transfers", 0),
            "fare": fare or None, "legs": legs}


def api_route(query):
    """/api/route?from=緯度,經度&to=緯度,經度 再加上下面其中一個 → 最多 3 種走法。

    - depart=YYYY-MM-DDTHH:MM：幾點出發（降落後怎麼走）
    - arrive=YYYY-MM-DDTHH:MM：幾點前要到（怎麼去機場）
    """
    origin, dest = parse_point(query.get("from")), parse_point(query.get("to"))
    mode = "arrive" if query.get("arrive") else "depart"
    try:
        when = datetime.strptime(query.get(mode, ""), "%Y-%m-%dT%H:%M").replace(tzinfo=TW)
    except ValueError:
        raise ValueError("時間格式應為 YYYY-MM-DDTHH:MM") from None
    now = datetime.now(TW)
    if mode == "depart":
        when = max(when, now)  # 已經過去的出發時間改用現在
        # 出發時間往後對齊 5 分鐘：TDX 不接受比現在早的出發時間（例如 03:05:22 往前對齊成 03:05 會回 400）
        up = (5 - when.minute % 5) % 5 or (5 if when.second or when.microsecond else 0)
        when = (when + timedelta(minutes=up)).replace(second=0, microsecond=0)
    elif when < now + timedelta(minutes=10):
        raise ValueError("要抵達的時間已經過了（或剩不到 10 分鐘），來不及規劃")
    else:
        # 抵達時間往前對齊 5 分鐘（快取才用得上），只會更早到、不會遲到
        when = when.replace(minute=when.minute - when.minute % 5, second=0, microsecond=0)
    key = (origin, dest, mode, when.isoformat())
    hit = _route_cache.get(key)
    if hit and time.time() - hit[0] < ROUTE_TTL:
        return hit[1]

    routes, seen, errors = [], set(), []
    for walk in WALK_LIMITS_MIN:
        try:
            found = ask_routes(origin, dest, mode, when, now, walk)
        except Exception as e:
            # TDX 在「這個步行上限內找不到走法」時常直接回 404，不是回空的結果；
            # 先記下來、繼續用下一個步行上限查，全部都失敗才把錯誤丟出去
            errors.append(e)
            continue
        for r in found:
            # 兩次查詢常給出同一種走法：出發、抵達時間和搭的車都一樣就只留一個
            same = (r["date"], r["start"], r["end"], tuple(l.get("name", "") for l in r["legs"] if l["type"] == "transit"))
            if same not in seen:
                seen.add(same)
                routes.append(r)
    if len(errors) == len(WALK_LIMITS_MIN):
        raise errors[0]
    if mode == "arrive":
        routes.sort(key=lambda r: (r["date"], r["start"]), reverse=True)  # 越晚出發越好（還能準時到）
    else:
        # 越早到的排越前面（TDX 給的順序不一定，曾把晚 30 分鐘到的排第一）；一樣時間到的，走比較少路的排前面
        routes.sort(key=lambda r: (datetime.strptime(r["date"] + r["start"], "%Y-%m-%d%H:%M") + timedelta(minutes=r["minutes"]),
                                   sum(l["minutes"] for l in r["legs"] if l["type"] == "pedestrian")))
    routes = routes[:ROUTE_MAX]
    for r in routes:  # 公車那幾段補上沿著道路的形狀，地圖才不會畫成站牌之間的直線
        for leg in r["legs"]:
            add_bus_path(leg)
    result = {"mode": mode, mode: when.strftime("%Y-%m-%dT%H:%M"), "routes": routes}
    _route_cache[key] = (time.time(), result)
    if len(_route_cache) > 300:  # 避免記憶體一直長大：太多就清掉最舊的一半
        for k in sorted(_route_cache, key=lambda k: _route_cache[k][0])[:150]:
            _route_cache.pop(k, None)
    return result


def ask_routes(origin, dest, mode, when, now, walk):
    """用某個步行上限（分鐘）問 TDX，回傳能用的走法（已整理成前端格式，還沒排序）。"""
    limit = when.strftime("%Y-%m-%dT%H:%M")
    now_text = now.strftime("%Y-%m-%dT%H:%M")
    ask = when  # 實際拿去問 TDX 的時間
    routes = []
    for attempt in range(2):
        params = {"origin": "%s,%s" % origin, "destination": "%s,%s" % dest, "gc": "1.0", "top": "3",
                  "transit": "3,4,5,6,7,8,9", "transfer_time": "0,60",
                  # TDX 的參數名稱：出發是 depart、抵達是 arrival（試過 arrive 會回 400）
                  ("arrival" if mode == "arrive" else "depart"): ask.strftime("%Y-%m-%dT%H:%M:%S"),
                  "first_mile_mode": "0", "first_mile_time": str(walk),
                  "last_mile_mode": "0", "last_mile_time": str(walk)}
        try:
            d = tdx_get(ROUTING_URL + "?" + urllib.parse.urlencode(params))
            if d.get("result") != "success":
                raise RuntimeError("TDX 路線規劃回傳失敗")
        except Exception:
            if attempt == 0:
                raise
            break  # 第二次（挪時間再問）失敗：保留第一次查到的
        raw = d.get("data", {}).get("routes", [])
        for r in raw:
            start, end = r.get("start_time", "")[:16], r.get("end_time", "")[:16]
            if mode == "depart" and start < limit:
                continue  # TDX 常給比出發時間早 10 多分鐘的走法（那班車已經開走了），不能用
            if mode == "arrive" and (end > limit or start < now_text):
                continue  # 會遲到的、或要在過去就出發的走法不能用
            try:
                routes.append(summarize_route(r))
            except (KeyError, TypeError):
                pass  # 格式不對的那一種走法就略過
        if mode == "depart":
            if len(routes) >= 2 or attempt == 1:
                break
            # TDX 的「指定出發時間」也不嚴格：問 10:00 出發，常只給 09:47 出發的走法（全被上面濾掉）。
            # 能用的不到 2 種時，改問晚 10 分鐘再查一次，通常就會給出 10:00 之後才出發的走法
            ask = when + timedelta(minutes=10)
            continue
        if routes or not raw or attempt == 1:
            break
        # TDX 的「指定抵達時間」不嚴格：要 10:20 到，常給 10:31 才到的走法（大概沒算最後走進機場那段）。
        # 全部都遲到時，把時間往前挪「最晚那條遲到的分鐘數」，再問一次（最多多問一次）
        late_min = max((datetime.fromisoformat(r["end_time"][:19]) - when.replace(tzinfo=None)).total_seconds() / 60
                       for r in raw if r.get("end_time"))
        ask = when - timedelta(minutes=math.ceil(late_min / 5) * 5)
        if late_min <= 0 or ask < now + timedelta(minutes=10):
            break  # 挪了之後已經來不及，就不用再問
    return routes


# ---------- 公車沿著道路的形狀（TDX 公車路線線型） ----------
# TDX 路線規劃只給經過的站牌，沒有道路形狀；站牌之間直接連線會穿過房子、抄捷徑。
# 所以另外向 TDX 要整條公車路線的線型，截出「上車站到下車站」那一段給地圖畫

# 客運業者代碼的開頭 → TDX 的縣市代碼（例如 KIN_0807 是金門、TPE_0303 是臺北）
AGENCY_CITY = {"KIN": "KinmenCounty", "TPE": "Taipei", "NWT": "NewTaipei", "TXG": "Taichung",
               "TNN": "Tainan", "KHH": "Kaohsiung"}
SHAPE_TTL = 86400        # 路線線型幾乎不會變，一天更新一次
SHAPE_NEAR_M = 300       # 上下車站離線型超過這個距離，就當作對不上（可能是另一個方向或另一條支線）


def parse_linestring(wkt):
    """'LINESTRING(118.41 24.44,118.42 24.45)' → [(24.44, 118.41), ...]（TDX 是先經度、後緯度）。"""
    nums = re.findall(r"-?\d+(?:\.\d+)?", wkt or "")
    return [(float(nums[i + 1]), float(nums[i])) for i in range(0, len(nums) - 1, 2)]


def project_m(p, a, b):
    """點 p 投影到線段 a→b 上：回傳 (距離公尺, 在線段上的比例 0～1, 投影點)。範圍很小，用平面近似。"""
    k = 111000 * math.cos(math.radians(p[0]))  # 這個緯度上，經度 1 度大約幾公尺
    ax, ay = (a[1] - p[1]) * k, (a[0] - p[0]) * 111000
    bx, by = (b[1] - p[1]) * k, (b[0] - p[0]) * 111000
    dx, dy = bx - ax, by - ay
    seg2 = dx * dx + dy * dy
    t = 0.0 if seg2 == 0 else max(0.0, min(1.0, -(ax * dx + ay * dy) / seg2))
    q = (a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1]))
    return math.hypot(ax + t * dx, ay + t * dy), t, q


def line_length_m(pts):
    return sum(distance_m(pts[i], pts[i + 1]) for i in range(len(pts) - 1))


def clip_shape(line, board, alight):
    """從一條路線線型截出「上車站 → 下車站」那段，回傳 (點列, 長度公尺)；對不上回傳 None。

    同一條路可能經過同一個地方兩次（環狀線、去回走同一條路），所以上車位置每個候選都試，
    下車位置一定要在上車位置之後，最後挑最短的那一段。
    """
    if len(line) < 2:
        return None
    near = [(i, *project_m(board, line[i], line[i + 1])) for i in range(len(line) - 1)]
    # 離上車站夠近的線段，連續的一串只留最近的那一個，當作一個上車候選
    starts, run = [], None
    for i, d, t, q in near:
        if d <= SHAPE_NEAR_M:
            if run is None or d < run[1]:
                run = (i, d, t, q)
        elif run is not None:  # 離開了上車站附近，這一串結束
            starts.append(run)
            run = None
    if run is not None:
        starts.append(run)
    best = None
    for si, _, st, sq in starts:
        # 在上車位置之後，找離下車站最近的位置
        end = None
        for i in range(si, len(line) - 1):
            d, t, q = project_m(alight, line[i], line[i + 1])
            if i == si and t < st:
                continue  # 同一段但在上車位置前面
            if end is None or d < end[0]:
                end = (d, i, q)
        if end is None or end[0] > SHAPE_NEAR_M:
            continue
        pts = [board, sq, *line[si + 1:end[1] + 1], end[2], alight]
        length = line_length_m(pts)
        if best is None or length < best[1]:
            best = (pts, length)
    return best


def fetch_shapes(city, route):
    """TDX 公車路線線型 → [[(緯度, 經度), ...], ...]，每個方向／支線一條。"""
    rows = tdx(f"/v2/Bus/Shape/City/{city}/{urllib.parse.quote(route, safe='')}",
               **{"$select": "RouteName,Geometry"})
    # TDX 會順便回傳名稱相近的路線（例如「藍1往金城繞環保局」），只留名稱完全一樣的
    return [parse_linestring(r.get("Geometry")) for r in rows
            if (r.get("RouteName") or {}).get("Zh_tw") == route]


def add_bus_path(leg):
    """替一段公車補上沿著道路的點列 leg["path"]；查不到或對不上就不加，地圖照舊用站牌連線。"""
    if leg.get("mode") != "Bus" or not leg.get("city") or not leg.get("name"):
        return
    if leg["from"]["lat"] is None or leg["to"]["lat"] is None:
        return
    try:
        shapes, _ = cached("shape_" + re.sub(r"[^\w-]", "_", f"{leg['city']}_{leg['name']}"), SHAPE_TTL,
                           lambda: fetch_shapes(leg["city"], leg["name"]))
    except Exception:
        return
    board, alight = (leg["from"]["lat"], leg["from"]["lng"]), (leg["to"]["lat"], leg["to"]["lng"])
    best = None
    for line in shapes:
        cut = clip_shape([tuple(p) for p in line], board, alight)
        if cut and (best is None or cut[1] < best[1]):
            best = cut
    # 截出來的路比站牌連線長太多，代表對錯方向或支線，寧可不用。
    # （TDX 給公車段的距離都是 0，只能拿站牌連線比；實測正常的情況是 1.0～1.2 倍）
    stops_m = line_length_m([tuple(p) for p in leg.get("stops") or []])
    if best and best[1] <= stops_m * 1.8 + 500:
        leg["path"] = [[round(p[0], 6), round(p[1], 6)] for p in best[0]]


# ---------- 步行、開車沿著道路的路線（FOSSGIS 的 OSRM 路徑服務） ----------
# TDX 的步行段只有起點、終點，計程車也沒有道路距離。改問 routing.openstreetmap.de（德國 FOSSGIS 協會架設，
# 用 OpenStreetMap 的道路資料），不用金鑰，但使用規則是：每秒最多 1 次、要帶明確的 User-Agent、
# 網頁要標示資料來源和「回報地圖錯誤」連結
OSRM_URL = {
    "walk": "https://routing.openstreetmap.de/routed-foot/route/v1/foot/",
    "drive": "https://routing.openstreetmap.de/routed-car/route/v1/driving/",
}
OSRM_TTL = 30 * 86400    # 道路很少變，同樣的起訖點一個月內直接用上次的結果
_osrm_lock = threading.Lock()
_osrm_last_call = [0.0]


def fetch_osrm(kind, origin, dest):
    """問 FOSSGIS 兩點之間怎麼走路（kind="walk"）或開車（"drive"）→ {path: [[緯度, 經度], ...], meters, minutes}。"""
    with _osrm_lock:  # 步行和開車是同一個服務，所有查詢一起排隊，間隔至少 1 秒（服務的使用規則）
        wait = 1.0 - (time.time() - _osrm_last_call[0])
        if wait > 0:
            time.sleep(wait)
        try:
            # 這個服務的座標順序是「經度,緯度」
            d = http_json(f"{OSRM_URL[kind]}{origin[1]},{origin[0]};{dest[1]},{dest[0]}?overview=full&geometries=geojson")
        finally:
            _osrm_last_call[0] = time.time()
    if d.get("code") != "Ok" or not d.get("routes"):
        raise RuntimeError("查不到步行路徑" if kind == "walk" else "查不到開車路線")
    r = d["routes"][0]
    out = {"path": [[round(lat, 6), round(lng, 6)] for lng, lat in r["geometry"]["coordinates"]],
           "meters": round(r["distance"])}
    if kind == "drive":
        out["minutes"] = round(r["duration"] / 60, 1)  # 路上沒車時的車程（分鐘）；塞車由網頁另外加
    return out


def api_osrm(kind, query):
    """/api/walk、/api/drive?from=緯度,經度&to=緯度,經度 → 沿著道路的路線。
    步行只用來畫線（分鐘數仍以 TDX 為準）；開車用來畫計程車路線、算車資和車程。"""
    origin, dest = parse_point(query.get("from")), parse_point(query.get("to"))
    key = kind + "_" + re.sub(r"[^\w-]", "_", f"{origin[0]},{origin[1]}_{dest[0]},{dest[1]}")
    data, _ = cached(key, OSRM_TTL, lambda: fetch_osrm(kind, origin, dest))
    return data


# ---------- 島上交通的地點搜尋（金門公車站牌） ----------
# TDX 的觀光景點資料拿不到（回 404），但金門很多站牌就用景點命名（莒光樓、翟山坑道、陳景蘭洋樓…），
# 所以拿全部公車站牌當作可以搜尋的地點清單。站牌幾乎不會變，一天更新一次就好
PLACES_TTL = 86400
SAME_PLACE_M = 1200       # 同名站牌相距多少公尺以內，算同一個地方（例如馬路兩側兩個方向的站牌、同一個村的幾個站）
HUB_STOPS = ("金城車站", "山外車站", "沙美車站", "烈嶼車站", "金門大學", "古寧頭戰史館")  # 同名但不同地方時，用最近的這幾站來區分


def distance_m(a, b):
    """兩個 (緯度, 經度) 之間的大約距離（公尺）；金門範圍很小，用平面近似就夠準。"""
    dy = (a[0] - b[0]) * 111000
    dx = (a[1] - b[1]) * 111000 * math.cos(math.radians(a[0]))
    return math.hypot(dx, dy)


def fetch_kinmen_places():
    """抓金門全部公車站牌 → [{name, lat, lng}]，同名又很近的合併成一個點。"""
    rows = tdx_get(TDX_BASE + "/v2/Bus/Stop/City/KinmenCounty?" + urllib.parse.urlencode(
        {"$format": "JSON", "$select": "StopName,StopPosition", "$top": "10000"}))
    groups = {}  # 名字 → [[(緯度, 經度), ...], ...]，每一組是同一個地方
    for r in rows:
        name = (r.get("StopName") or {}).get("Zh_tw", "").strip()
        pos = r.get("StopPosition") or {}
        if not name or pos.get("PositionLat") is None:
            continue
        pt = (pos["PositionLat"], pos["PositionLon"])
        clusters = groups.setdefault(name, [])
        for c in clusters:
            if distance_m(c[0], pt) <= SAME_PLACE_M:
                c.append(pt)
                break
        else:
            clusters.append([pt])
    # 每一組取平均位置
    centers = {name: [(sum(p[0] for p in c) / len(c), sum(p[1] for p in c) / len(c)) for c in clusters]
               for name, clusters in groups.items()}
    hubs = {h: centers[h][0] for h in HUB_STOPS if h in centers}
    places = []
    for name, pts in centers.items():
        for pt in pts:
            label = name
            if len(pts) > 1 and hubs:  # 同名但在不同地方：加上「近 某某車站」
                near = min(hubs, key=lambda h: distance_m(hubs[h], pt))
                label = f"{name}（近{near}）"
            places.append({"name": label, "lat": round(pt[0], 6), "lng": round(pt[1], 6)})
    places.sort(key=lambda p: p["name"])
    return places


def fetch_kinmen_spots():
    """抓 TDX 觀光資料裡金門的景點、旅宿 → [{name, lat, lng, address, kind}]，沒有座標的略過。"""
    out = []
    for path, key, kind in (("/v2/Tourism/ScenicSpot/KinmenCounty", "ScenicSpotName", "景點"),
                            ("/v2/Tourism/Hotel/KinmenCounty", "HotelName", "旅宿")):
        rows = tdx(path, **{"$select": f"{key},Address,Position", "$top": "5000"})
        for r in rows or []:
            name = (r.get(key) or "").strip()
            pos = r.get("Position") or {}
            if not name or pos.get("PositionLat") is None or pos.get("PositionLon") is None:
                continue
            out.append({"name": name, "lat": round(pos["PositionLat"], 6), "lng": round(pos["PositionLon"], 6),
                        "address": (r.get("Address") or "").strip(), "kind": kind})
    if not out:
        raise ValueError("TDX 沒有金門的景點、旅宿資料")
    out.sort(key=lambda p: p["name"])
    return out


def api_places():
    """/api/places → 金門可以搜尋的地點：公車站牌（places）＋景點、旅宿（spots）。

    兩份清單分開抓：其中一份抓不到時，另一份照樣回傳，錯誤寫在 errors 裡。
    """
    places, meta = cached("kinmen_places", PLACES_TTL, fetch_kinmen_places)
    errors = {}
    spots, _ = safe("spots", lambda: cached("kinmen_spots", PLACES_TTL, fetch_kinmen_spots), errors)
    return {"places": places, "meta": meta, "spots": spots or [], "errors": errors}


# ---------- 未來日期的航班（TDX 定期航班時刻表） ----------
WEEKDAY_KEYS = ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]


def api_schedule(query):
    """/api/schedule?date=YYYY-MM-DD → 那天金門進出的表定航班（格式跟 /api/status 的航班一樣）。

    官網只有當天的即時班表，所以未來日期改用航空公司公布的定期班表：
    每筆寫著有效期間和星期幾有飛。沒有加班機、也沒有即時狀態。
    """
    try:
        day = datetime.strptime(query.get("date", ""), "%Y-%m-%d").date()
    except ValueError:
        raise ValueError("日期格式應為 YYYY-MM-DD") from None
    today = datetime.now(TW).date()
    if not today <= day <= today + timedelta(days=90):
        raise ValueError("只能查今天到 90 天內的航班")
    rows, meta = cached("air_sched", TTL["air_sched"], lambda: tdx(
        "/v2/Air/GeneralSchedule/Domestic",
        **{"$filter": "DepartureAirportID eq 'KNH' or ArrivalAirportID eq 'KNH'"}))
    text = day.isoformat()
    weekday = WEEKDAY_KEYS[day.weekday()]
    # 同一個班號可能有新舊兩版（例如 11 月公告 10:20、12 月公告改成 10:15），留「比較新公告」的那筆
    best = {}
    for r in rows:
        if not (r.get("ScheduleStartDate", "") <= text <= r.get("ScheduleEndDate", "") and r.get(weekday)):
            continue
        key = (r["FlightNumber"], r["DepartureAirportID"], r["ArrivalAirportID"])
        if key not in best or r["ScheduleStartDate"] > best[key]["ScheduleStartDate"]:
            best[key] = r
    # stale：重抓失敗、沿用較早下載的班表
    result = {"date": text, "departures": [], "arrivals": [], "updated": meta["updated"], "stale": meta["stale"],
              "last_date": max((r.get("ScheduleEndDate", "") for r in rows), default="")}
    for r in best.values():
        kind = "departures" if r["DepartureAirportID"] == "KNH" else "arrivals"
        airline = r.get("AirlineID", "")
        number = r["FlightNumber"][len(airline):] if r["FlightNumber"].startswith(airline) else r["FlightNumber"]
        airport = r["ArrivalAirportID"] if kind == "departures" else r["DepartureAirportID"]
        result[kind].append({
            "date": text, "flight": f"{airline} {number}".strip(), "airline": AIRLINES.get(airline, airline),
            "airport": airport, "airport_name": AIRPORTS.get(airport, airport),
            # 離境看起飛時間、抵達看到達時間，跟官網班表一致
            "scheduled": r["DepartureTime"] if kind == "departures" else r["ArrivalTime"],
            # 另一端的時間：飛來金門的航班＝臺灣起飛時間；飛離金門的航班＝到臺灣的時間（小三通規劃用）
            "other_time": r["ArrivalTime"] if kind == "departures" else r["DepartureTime"],
            "actual": "", "estimated": "", "gate": "", "remark": "", "label": "表定",
            "status": "planned", "booking": None,
        })
    for kind in ("departures", "arrivals"):
        result[kind].sort(key=lambda f: f["scheduled"])
    return result


def km_between(lat1, lng1, lat2, lng2):
    """兩點的大約距離（公里），短距離用平面近似就夠了。"""
    dx = (lng2 - lng1) * 111.32 * math.cos(math.radians((lat1 + lat2) / 2))
    return math.hypot(dx, (lat2 - lat1) * 110.57)


def nearest_stop(stops, point, name):
    """在一條路線的站序裡，找最接近 point 的站，回傳索引；200 公尺內找不到就比對站名開頭。

    路線規劃的站名常常跟公車系統不同（例如「臺中國際機場」vs「臺中國際機場1月台」），所以以座標為主。
    """
    best, best_km = None, 0.2
    for i, s in enumerate(stops):
        pos = s.get("StopPosition") or {}
        if point and pos.get("PositionLat") is not None:
            km = km_between(point[0], point[1], pos["PositionLat"], pos["PositionLon"])
            if km < best_km:
                best, best_km = i, km
    if best is None and name:
        best = next((i for i, s in enumerate(stops) if s["StopName"]["Zh_tw"].startswith(name)), None)
    return best


def api_bus_realtime(query):
    """/api/bus_realtime?city=&route=&board=名稱&board_at=緯度,經度&alight=名稱&alight_at=緯度,經度

    回傳這路公車在上車站的即時到站。同一站兩個方向都會經過，所以用「上車站排在下車站前面」的方向。
    """
    city, route = query.get("city", ""), query.get("route", "")
    if city not in TDX_CITIES or not route:
        raise ValueError("缺少縣市或路線")
    board_at = parse_point(query["board_at"]) if query.get("board_at") else None
    alight_at = parse_point(query["alight_at"]) if query.get("alight_at") else None
    safe_key = re.sub(r"[^\w-]", "_", f"{city}_{route}")
    path_route = urllib.parse.quote(route, safe="")
    sor, _ = cached("sor_" + safe_key, 86400, lambda: tdx(f"/v2/Bus/StopOfRoute/City/{city}/{path_route}"))

    # 找出上車站的站牌代碼（StopUID），以及要搭的方向
    target = None
    for x in sor or []:
        if x["RouteName"]["Zh_tw"] != route:
            continue  # TDX 會順便回傳名稱相近的路線
        i = nearest_stop(x["Stops"], board_at, query.get("board"))
        j = nearest_stop(x["Stops"], alight_at, query.get("alight"))
        if i is not None and (j is None or i < j):
            target = (x["Direction"], x["Stops"][i]["StopUID"], x["Stops"][i]["StopName"]["Zh_tw"])
            if j is not None:
                break  # 上下車站都對到、順序也對，就是這個方向
    if not target:
        return {"found": False, "eta": None, "reason": "公車系統裡找不到這個站"}

    direction, stop_uid, stop_name = target
    flt = "StopUID eq '%s'" % stop_uid.replace("'", "''")  # OData 字串裡的單引號要寫兩次
    eta, meta = cached("rt_" + re.sub(r"[^\w-]", "_", f"{safe_key}_{stop_uid}"), 60,
                       lambda: tdx(f"/v2/Bus/EstimatedTimeOfArrival/City/{city}/{path_route}", **{"$filter": flt}))
    if meta.get("stale") and time.time() - meta["updated"] > 300:
        eta = []  # 即時到站超過 5 分鐘就不準了，寧可顯示查不到
    rows = [bus_eta(e) for e in eta or []
            if e["RouteName"]["Zh_tw"] == route and e.get("Direction") == direction]
    rows.sort(key=lambda x: (x["minutes"] is None, x["minutes"] or 0))
    return {"found": bool(rows), "eta": rows[0] if rows else None, "stop": stop_name, "updated": meta["updated"]}


BUS_STATUS = {1: "尚未發車", 2: "交管不停靠", 3: "末班車已過", 4: "今日未營運"}


def bus_eta(e):
    sec = e.get("EstimateTime")
    return {"route": e["RouteName"]["Zh_tw"],
            "minutes": sec // 60 if sec is not None else None,
            "status": BUS_STATUS.get(e.get("StopStatus"), ""),
            "next_bus": (e.get("NextBusTime") or "")[11:16]}


class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *a, **kw):
        super().__init__(*a, directory=os.path.join(ROOT, "public"), **kw)

    def send_json(self, obj, code=200):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        url = urllib.parse.urlparse(self.path)
        try:
            if url.path == "/api/status":
                return self.send_json(api_status())
            if url.path == "/api/alternatives":
                return self.send_json(api_alternatives())
            if url.path == "/api/weather":
                return self.send_json(api_weather())
            if url.path == "/api/places":
                return self.send_json(api_places())
            # 路線規劃和公車即時：參數來自網址，每個參數只取第一個值
            query = {k: v[0] for k, v in urllib.parse.parse_qs(url.query).items()}
            if url.path == "/api/route":
                return self.send_json(api_route(query))
            if url.path == "/api/bus_realtime":
                return self.send_json(api_bus_realtime(query))
            if url.path in ("/api/walk", "/api/drive"):
                return self.send_json(api_osrm(url.path[5:], query))
            if url.path == "/api/schedule":
                return self.send_json(api_schedule(query))
            if url.path == "/api/ferry":
                return self.send_json(api_ferry(query))
        except ValueError as e:  # 參數錯誤
            return self.send_json({"error": str(e)}, 400)
        except Exception as e:
            msg = str(e)
            if "429" in msg:
                msg = "TDX 查詢太頻繁，請過一分鐘再試"
            return self.send_json({"error": msg}, 500)
        return super().do_GET()

    def log_message(self, fmt, *args):
        if args and "/api/" in str(args[0]):
            sys.stderr.write("%s %s\n" % (self.log_date_time_string(), fmt % args))


def ship_updater():
    """背景執行：缺當月船班表就下載；之後每 12 小時檢查一次（月底會抓到下個月的公告）。"""
    while True:
        now = datetime.now(TW)
        nxt = (now.replace(day=1) + timedelta(days=32)).strftime("%Y-%m")
        have = set(os.listdir(ships.SHIP_DIR)) if os.path.isdir(ships.SHIP_DIR) else set()
        if now.strftime("%Y-%m") + ".json" not in have or (now.day >= 20 and nxt + ".json" not in have):
            try:
                ships.update(log=lambda m: print("[船班表]", m))
            except Exception as e:
                print("[船班表] 更新失敗：", e)
        time.sleep(12 * 3600)


def main():
    load_env()
    missing = [k for k in ("TDX_CLIENT_ID", "TDX_CLIENT_SECRET", "CWA_API_KEY") if not os.environ.get(k)]
    if missing:
        print("缺少設定：" + "、".join(missing) + "，請參考 .env.example 建立 .env")
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
    print(f"金門交通助手：http://localhost:{port}/")
    threading.Thread(target=ship_updater, daemon=True).start()
    Server(("", port), Handler).serve_forever()


class Server(ThreadingHTTPServer):
    def handle_error(self, request, client_address):
        if isinstance(sys.exc_info()[1], (BrokenPipeError, ConnectionResetError)):
            return  # 瀏覽器在回應前關掉連線，不必印錯誤
        super().handle_error(request, client_address)


if __name__ == "__main__":
    main()
