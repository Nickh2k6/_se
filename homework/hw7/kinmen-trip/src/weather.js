// 天氣：金門的觀測、濃霧特報、逐時預報（給 /api/status 用），以及各航點天氣（/api/weather）
// 對應 hw3/server.py 的 summarize_*、kinmen_fog_alerts、fog_risk、api_weather

import { HOUR_MS, TTL, cached, cwa, errText, safe } from './common.js';
import { loadAlternatives } from './ferry.js';

// '>30'、'5'、'<0.1' → 公里數，無法解析回傳 null
function parseVisibility(desc) {
  const m = /[\d.]+/.exec(desc || '');
  const km = m ? parseFloat(m[0]) : NaN;
  return Number.isNaN(km) ? null : km;
}

export function summarizeObs(records) {
  return summarizeStation(records.Station[0]);
}

// 把氣象署一個測站的觀測整理成前端要的格式（金門和各航點共用）
export function summarizeStation(st) {
  const w = st.WeatherElement;
  return {
    station: st.StationName, time: st.ObsTime.DateTime,
    weather: w.Weather ?? null, visibility_desc: w.VisibilityDescription ?? null,
    visibility_km: parseVisibility(w.VisibilityDescription),
    temp: w.AirTemperature ?? null, humidity: w.RelativeHumidity ?? null,
    wind: w.WindSpeed ?? null,
  };
}

// 氣象署縣市 36 小時預報（F-C0032-001）→ {縣市: [{start, end, wx, pop, min_t, max_t}, ...]}
function summarizeCountyForecast(records) {
  const names = { Wx: 'wx', PoP: 'pop', MinT: 'min_t', MaxT: 'max_t' };
  const out = {};
  for (const loc of records.location) {
    const slots = {}; // 以時段開始時間為鍵，把天氣、降雨機率、溫度合在一起
    for (const e of loc.weatherElement) {
      const key = names[e.elementName];
      if (!key) continue;
      for (const t of e.time) {
        slots[t.startTime] ??= { start: t.startTime, end: t.endTime };
        slots[t.startTime][key] = t.parameter.parameterName;
      }
    }
    out[loc.locationName] = Object.keys(slots).sort().map((k) => slots[k]);
  }
  return out;
}

// 濃霧特報裡跟金門有關、還沒過期的
export function kinmenFogAlerts(records) {
  const out = [];
  for (const i of records.info ?? []) {
    const areas = (i.area ?? []).map((a) => a.areaDesc ?? '');
    if (!areas.some((a) => a.includes('金門')) && !(i.description ?? '').includes('金門')) continue;
    if (Date.parse(i.expires) < Date.now()) continue;
    out.push({
      headline: i.headline ?? null, description: i.description ?? null,
      effective: i.effective ?? null, expires: i.expires ?? null, web: i.web ?? null,
    });
  }
  return out;
}

// 字串或數字 → 數字；空的或不是數字回傳 null（對應 Python float() 失敗）
function num(x) {
  if (x === null || x === undefined || String(x).trim() === '') return null;
  const n = Number(x);
  return Number.isNaN(n) ? null : n;
}

// 以露點差、濕度、風速推估起霧可能（推估，非官方）
function fogRisk(temp, dew, rh, wind, weather) {
  if (weather && weather.includes('霧')) return 'high';
  const [t, d, h, w] = [temp, dew, rh, wind].map(num);
  if ([t, d, h, w].includes(null)) return 'unknown';
  const spread = t - d;
  if (spread <= 1.5 && h >= 90 && w <= 4) return 'high';
  if (spread <= 3 && h >= 85) return 'medium';
  return 'low';
}

// 金湖鎮逐時預報 → 接下來 24 個時段（天氣、溫度、露點、起霧推估）
export function summarizeForecast(records) {
  const loc = records.Locations[0].Location[0];
  const byTime = {};
  for (const e of loc.WeatherElement) {
    for (const t of e.Time) {
      const key = t.DataTime || t.StartTime;
      byTime[key] = { ...byTime[key], ...t.ElementValue[0] };
    }
  }
  const slots = [];
  let weather = null;
  let wind = null;
  for (const key of Object.keys(byTime).sort()) {
    const v = byTime[key];
    // 天氣現象、風速不是每小時都有，沿用上一筆
    weather = v.Weather ?? weather;
    wind = v.WindSpeed ?? wind;
    if (!('Temperature' in v) || Date.parse(key) < Date.now() - HOUR_MS) continue;
    slots.push({
      time: key, temp: v.Temperature ?? null, dew: v.DewPoint ?? null,
      humidity: v.RelativeHumidity ?? null, wind, weather,
      fog: fogRisk(v.Temperature, v.DewPoint, v.RelativeHumidity, wind, weather),
    });
  }
  return { town: loc.LocationName, slots: slots.slice(0, 24) };
}

// Python 的 `not data`：null、空物件、空陣列都算沒有資料
export function isEmpty(data) {
  return !data || (typeof data === 'object' && Object.keys(data).length === 0);
}

// 把 API 原始資料整理成前端要的格式。
// 格式不如預期（少欄位、空陣列）時，只讓這一項變成「抓不到」，不讓整個 API 壞掉
export function parseOrNull(name, fn, data, meta, errors) {
  if (isEmpty(data)) return null;
  try {
    return fn(data);
  } catch (e) {
    errors[name] = `資料格式無法解析（${errText(e)}）`;
    meta[name] = null;
    return null;
  }
}

// 各航點的即時天氣（氣象署局屬測站）與縣市 36 小時預報，地圖點航點時顯示
export async function apiWeather(env) {
  const { airports } = loadAlternatives();
  const errors = {};
  const list = Object.values(airports);
  const stations = [...new Set(list.map((a) => a.station).filter(Boolean))].sort();
  const counties = [...new Set(list.map((a) => a.county).filter(Boolean))].sort();
  const [obs, fc] = await Promise.all([
    safe('airport_obs', () => cached(env, 'airport_obs', TTL.airport_obs,
      () => cwa(env, 'O-A0003-001', { StationId: stations })), errors),
    safe('county_fcst', () => cached(env, 'county_fcst', TTL.county_fcst,
      () => cwa(env, 'F-C0032-001', { locationName: counties })), errors),
  ]);

  // 個別測站格式不對時只略過那一站，不讓整個 API 壞掉
  const byStation = {};
  for (const st of obs.data?.Station ?? []) {
    try {
      byStation[st.StationId] = summarizeStation(st);
    } catch { /* 略過這一站 */ }
  }
  const byCounty = parseOrNull('county_fcst', summarizeCountyForecast, fc.data, {}, errors) ?? {};
  for (const m of [obs.meta, fc.meta]) { // 有舊資料可用時，把錯誤一併告訴前端
    if (m?.error) errors.weather ??= m.error;
  }

  const out = {};
  for (const [code, a] of Object.entries(airports)) {
    out[code] = {
      obs: byStation[a.station] ?? null, county: a.county ?? null,
      forecast: byCounty[a.county] ?? [],
    };
  }
  return { airports: out, errors, updated: obs.meta?.updated ?? null };
}
