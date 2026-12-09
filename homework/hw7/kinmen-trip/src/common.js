// 共用工具：臺灣時間、參數錯誤、對外連線、快取、TDX 與氣象署 API
// 對應 hw3/server.py 的「設定」「HTTP 與快取」「TDX」三段

export const TDX_TOKEN_URL = 'https://tdx.transportdata.tw/auth/realms/TDXConnect/protocol/openid-connect/token';
export const TDX_BASE = 'https://tdx.transportdata.tw/api/basic';
const CWA_BASE = 'https://opendata.cwa.gov.tw/api/v1/rest/datastore';
const USER_AGENT = 'kinmen-trip-helper/1.0';

// 各資料快取秒數
export const TTL = {
  dep: 120, arr: 120, obs: 600, fog: 600, fcst: 1800, bus_eta: 60,
  bus_routes: 86400, ship_routes: 86400, airport_obs: 600, county_fcst: 1800,
  air_sched: 6 * 3600,
};
// API 失敗時，舊資料最多還能用多久（秒）。超過就當成抓不到，免得拿好幾天前的天氣判斷今天
const MAX_STALE = {
  dep: 1800, arr: 1800, kma_dep: 1800, kma_arr: 1800,
  obs: 3600, fog: 3600, fcst: 6 * 3600, bus_eta: 300, ship_routes: 7 * 86400,
  airport_obs: 3600, county_fcst: 6 * 3600, air_sched: 7 * 86400,
  kinmen_places: 30 * 86400,
};

// ---------- 臺灣時間 ----------
// Worker 的時鐘是 UTC。這裡的「臺灣時間」是把時間往後加 8 小時的 Date，
// 之後一律用 getUTC*／toISOString 讀，讀出來的就是臺灣的年月日時分。

export const HOUR_MS = 3600 * 1000;
export const MINUTE_MS = 60 * 1000;

export function twNow() {
  return new Date(Date.now() + 8 * HOUR_MS);
}

// 'YYYY-MM-DD'
export function ymd(d) {
  return d.toISOString().slice(0, 10);
}

// 'YYYY-MM-DDTHH:MM'
export function ymdhm(d) {
  return d.toISOString().slice(0, 16);
}

// 臺灣時間 → 帶時區的 ISO 字串，例如 '2026-12-10T09:30:00+08:00'（跟 Python 的 now.isoformat() 一樣能被前端解析）
export function twIso(d) {
  return d.toISOString().slice(0, 19) + '+08:00';
}

// 'YYYY-MM-DD' → 那天 00:00 的臺灣時間 Date；格式不對回傳 null
export function parseYmd(text) {
  const m = /^(\d{4})-(\d{1,2})-(\d{1,2})$/.exec(text || '');
  if (!m) return null;
  const d = new Date(Date.UTC(+m[1], +m[2] - 1, +m[3]));
  return d.getUTCMonth() === +m[2] - 1 ? d : null; // 擋掉 2 月 30 日這種不存在的日期
}

// 只取日期部分（臺灣時間的當天 00:00）
export function dayOf(d) {
  return new Date(Date.UTC(d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate()));
}

// ---------- 數字與座標 ----------

// 四捨六入五成雙，跟 Python 的 round() 一樣（JavaScript 的 Math.round 遇到 .5 一律進位，分鐘數會差 1）
export function pyRound(x) {
  const f = Math.floor(x);
  const diff = x - f;
  if (diff > 0.5) return f + 1;
  if (diff < 0.5) return f;
  return f % 2 === 0 ? f : f + 1;
}

// '24.25,120.60' → [24.25, 120.6]；只接受臺灣、金門、馬祖附近的座標
export function parsePoint(text) {
  const parts = (text ?? '').split(',');
  const nums = parts.map((x) => (x.trim() === '' ? NaN : Number(x)));
  if (nums.length !== 2 || nums.some(Number.isNaN)) throw new BadRequest('座標格式應為「緯度,經度」');
  const [lat, lng] = nums;
  if (!(lat >= 21 && lat <= 27 && lng >= 117 && lng <= 123)) throw new BadRequest('座標不在臺灣、金門、馬祖範圍內');
  return [Math.round(lat * 1e4) / 1e4, Math.round(lng * 1e4) / 1e4];
}

// ---------- 錯誤 ----------

// 參數錯誤（對應 Python 的 ValueError），回 400
export class BadRequest extends Error {}

export function errText(e) {
  return String(e?.message ?? e);
}

// ---------- 對外連線 ----------

export async function httpJson(url, { headers = {}, body } = {}) {
  const res = await fetch(url, {
    method: body ? 'POST' : 'GET',
    headers: { 'User-Agent': USER_AGENT, ...headers },
    body,
  });
  if (!res.ok) {
    const err = new Error(`HTTP ${res.status}`);
    err.status = res.status;
    err.statusText = res.statusText;
    throw err;
  }
  return res.json(); // gzip 由 fetch 自動解壓
}

// ---------- 快取 ----------
// 兩層：先看這個 Worker 實例的記憶體，再看 D1 資料庫（所有實例共用、重新部署也還在）

const memory = new Map(); // key → { ts（Unix 秒）, data }

async function readDb(env, key) {
  if (!env.DB) return null;
  try {
    const row = await env.DB.prepare('SELECT ts, data FROM cache WHERE key = ?').bind(key).first();
    return row ? { ts: row.ts, data: JSON.parse(row.data) } : null;
  } catch (e) {
    console.error('讀快取失敗', key, errText(e));
    return null;
  }
}

async function writeDb(env, key, entry) {
  if (!env.DB) return;
  try {
    await env.DB.prepare('INSERT OR REPLACE INTO cache (key, ts, data) VALUES (?, ?, ?)')
      .bind(key, entry.ts, JSON.stringify(entry.data)).run();
  } catch (e) {
    console.error('寫快取失敗', key, errText(e));
  }
}

function remember(key, entry) {
  if (memory.size > 500) memory.clear(); // 避免記憶體一直長大
  memory.set(key, entry);
}

// 回傳 { data, meta }。過期就重抓；重抓失敗則回傳舊資料並標示 stale。
// 舊資料超過 MAX_STALE 的期限就不再使用，直接把錯誤丟出去。
// allowStale 設成 false 時，重抓失敗就直接丟錯誤，不拿舊資料（路線規劃用：舊的走法可能已經不能搭）
export async function cached(env, key, ttl, fetcher, { allowStale = true } = {}) {
  const fresh = (e) => e && Date.now() / 1000 - e.ts < ttl;
  let entry = memory.get(key);
  if (!fresh(entry)) {
    // 記憶體沒有或過期：別的實例可能已經更新過 D1，先看 D1
    const fromDb = await readDb(env, key);
    if (fromDb && (!entry || fromDb.ts > entry.ts)) {
      entry = fromDb;
      remember(key, entry);
    }
  }
  if (fresh(entry)) return { data: entry.data, meta: { updated: entry.ts, stale: false } };

  let data;
  try {
    data = await fetcher();
  } catch (e) { // 網路錯誤、限流、金鑰錯誤都走這裡
    // 舊資料還在期限內才拿來用；太舊的寧可顯示「抓不到」
    if (allowStale && entry && Date.now() / 1000 - entry.ts < (MAX_STALE[key] ?? 3600)) {
      return { data: entry.data, meta: { updated: entry.ts, stale: true, error: errText(e) } };
    }
    throw e;
  }
  entry = { ts: Date.now() / 1000, data };
  remember(key, entry);
  await writeDb(env, key, entry);
  return { data, meta: { updated: entry.ts, stale: false } };
}

// ---------- TDX ----------

let tdxToken = { value: null, exp: 0 };
let tdxQueue = Promise.resolve(); // 所有 TDX 請求排隊
let tdxLastCall = 0;

async function getTdxToken(env) {
  if (tdxToken.value && Date.now() / 1000 < tdxToken.exp - 60) return tdxToken.value;
  if (!env.TDX_CLIENT_ID || !env.TDX_CLIENT_SECRET) throw new Error('沒有設定 TDX 金鑰');
  const d = await httpJson(TDX_TOKEN_URL, {
    headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
    body: new URLSearchParams({
      grant_type: 'client_credentials',
      client_id: env.TDX_CLIENT_ID,
      client_secret: env.TDX_CLIENT_SECRET,
    }).toString(),
  });
  tdxToken = { value: d.access_token, exp: Date.now() / 1000 + (d.expires_in ?? 3600) };
  return tdxToken.value;
}

// 對 TDX 發請求（任何網址都走這裡，才能一起排隊、避開限流）。
// TDX 限流很嚴，同一個 Worker 實例裡的請求排隊、間隔至少 1.5 秒
export function tdxGet(env, url) {
  const run = async () => {
    const wait = 1500 - (Date.now() - tdxLastCall);
    if (wait > 0) await new Promise((r) => setTimeout(r, wait));
    try {
      return await httpJson(url, { headers: { Authorization: 'Bearer ' + await getTdxToken(env) } });
    } catch (e) {
      if (e.status) throw new Error(`TDX ${e.status}（${e.status === 429 ? '限流' : e.statusText || 'HTTP 錯誤'}）`);
      throw e;
    } finally {
      tdxLastCall = Date.now();
    }
  };
  const result = tdxQueue.then(run, run);
  tdxQueue = result.catch(() => {}); // 前一個失敗不影響後面排隊
  return result;
}

export function tdx(env, path, params = {}) {
  const q = new URLSearchParams({ $format: 'JSON', ...params });
  return tdxGet(env, `${TDX_BASE}${path}?${q}`);
}

// ---------- 中央氣象署 ----------

// params 的值可以是陣列（同一個參數放好幾個值，例如好幾個測站）
export async function cwa(env, dataset, params = {}) {
  if (!env.CWA_API_KEY) throw new Error('沒有設定氣象署金鑰');
  const q = new URLSearchParams({ Authorization: env.CWA_API_KEY });
  for (const [k, v] of Object.entries(params)) {
    for (const one of [].concat(v)) q.append(k, one);
  }
  let d;
  try {
    d = await httpJson(`${CWA_BASE}/${dataset}?${q}`);
  } catch (e) {
    throw new Error(`氣象署 ${errText(e)}`); // 不把含金鑰的網址放進錯誤訊息
  }
  if (d.success !== 'true') throw new Error('氣象署 API 回傳失敗');
  return d.records;
}

// 某一項資料抓失敗時，只記下錯誤、回傳空的，不讓整個 API 壞掉（對應 Python 的 safe）
export async function safe(name, fn, errors) {
  try {
    return await fn();
  } catch (e) {
    errors[name] = errText(e);
    return { data: null, meta: null };
  }
}
