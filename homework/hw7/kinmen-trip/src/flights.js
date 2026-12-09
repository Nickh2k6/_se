// 航班：今天的即時航班與停飛風險（/api/status）、未來日期的表定航班（/api/schedule）
// 對應 hw3/server.py 的「資料整理」「金門航空站官網」、analyze、api_status、api_schedule

import {
  BadRequest, TTL, cached, cwa, dayOf, errText, parseYmd, safe, tdx, twIso, twNow, ymd,
} from './common.js';
import { kinmenFogAlerts, parseOrNull, summarizeForecast, summarizeObs } from './weather.js';

const KINMEN_STATION = '467110'; // 氣象署金門站（金城鎮）
const AIRPORT_TOWN = '金湖鎮'; // 尚義機場所在鄉鎮，用它的預報
const DAY_MS = 86400 * 1000;

const AIRPORTS = {
  KNH: '金門', TSA: '臺北松山', TPE: '桃園', RMQ: '臺中', KHH: '高雄',
  TNN: '臺南', CYI: '嘉義', MZG: '澎湖', LZN: '馬祖南竿', MFK: '馬祖北竿',
  HUN: '花蓮', TTT: '臺東', PIF: '屏東',
};
const AIRLINES = { AE: '華信航空', B7: '立榮航空', DA: '德安航空', CI: '中華航空', BR: '長榮航空' };

// ---------- 資料整理 ----------

// 把 FIDS 的備註轉成狀態代碼
function flightStatus(remark) {
  const r = remark || '';
  const has = (...words) => words.some((w) => r.includes(w));
  if (r.includes('取消')) return 'cancelled';
  if (r.includes('延')) return 'delayed';
  if (has('已飛', '出發', '離站', '抵達', '已到')) return 'done';
  if (r.includes('更改')) return 'changed';
  if (has('檢查', '安檢', '登機', '報到')) return 'boarding';
  return 'ontime';
}

// 備註用語不直覺，統一成好懂的說法（TDX 的「檢查」就是官網的「安檢」）
const REMARK_LABEL = { 檢查: '安檢中', 安檢: '安檢中', 已飛: '已起飛', 出發: '已起飛', 離站: '已起飛' };

function flightRecord(date, airline, number, airport, sched, actual, est, remark, gate = '', booking = null) {
  remark = remark || '';
  const status = flightStatus(remark);
  const m = /預計(?:到站)?(\d{1,2}:\d{2})/.exec(remark);
  if (m) est = m[1];
  // TDX 和官網都會在還沒起飛／抵達的航班填「實際時間」（其實是預估），只在已完成時才採用
  if (status !== 'done') actual = '';
  return {
    date, flight: `${airline} ${number}`.trim(),
    airline: AIRLINES[airline] ?? airline,
    airport, airport_name: AIRPORTS[airport] ?? airport,
    scheduled: sched, actual, estimated: est !== sched ? est : '',
    gate, remark, label: REMARK_LABEL[remark] ?? remark,
    status, booking,
  };
}

// 依（日期, 表定時間）排序
const byDateTime = (a, b) => cmp(a.date || '', b.date || '') || cmp(a.scheduled, b.scheduled);
function cmp(a, b) {
  return a < b ? -1 : a > b ? 1 : 0;
}

// TDX FIDS → 統一格式
function normalizeFlights(rows, kind) {
  const d = kind === 'dep' ? 'Departure' : 'Arrival';
  const hm = (s) => (s || '').slice(11, 16);
  return rows.map((f) => flightRecord(
    f.FlightDate ?? null, f.AirlineID ?? '', f.FlightNumber ?? '',
    kind === 'dep' ? f.ArrivalAirportID : f.DepartureAirportID,
    hm(f[`Schedule${d}Time`]), hm(f[`Actual${d}Time`]), hm(f[`Estimated${d}Time`]),
    f[`${d}Remark`] ?? '', f.Gate ?? '',
  )).sort(byDateTime);
}

// ---------- 金門航空站官網 ----------

const KMA_URL = {
  dep: 'https://www.kma.gov.tw/main/MoreDeparture.aspx',
  arr: 'https://www.kma.gov.tw/main/MoreArrival.aspx',
};
// 用表頭的中文找欄位，官網調整欄位順序也不會抓錯
const KMA_COLS = {
  date: '日期', airline: '航空公司', flight: '班次', airport: '機場',
  sched_dep: '預計起飛', act_dep: '實際起飛', sched_arr: '預計到站',
  act_arr: '實際到站', remark: '備註', booking: '訂位',
};
const KMA_AIRLINES = { 華信: 'AE', 立榮: 'B7', 德安: 'DA' };
const KMA_AIRPORTS = {
  臺北: 'TSA', 台北: 'TSA', 桃園: 'TPE', 臺中: 'RMQ', 台中: 'RMQ', 嘉義: 'CYI',
  臺南: 'TNN', 台南: 'TNN', 高雄: 'KHH', 澎湖: 'MZG', 屏東: 'PIF',
  花蓮: 'HUN', 臺東: 'TTT', 台東: 'TTT',
};

// HTML 的特殊字元（&amp;、&#39;…）轉回原本的字
function unescapeHtml(s) {
  const named = { amp: '&', lt: '<', gt: '>', quot: '"', apos: "'", nbsp: ' ' };
  return s.replace(/&(#x[0-9a-f]+|#\d+|[a-z]+);/gi, (all, code) => {
    if (code[0] === '#') {
      const n = code[1] === 'x' || code[1] === 'X' ? parseInt(code.slice(2), 16) : parseInt(code.slice(1), 10);
      return String.fromCodePoint(n);
    }
    return named[code.toLowerCase()] ?? all;
  });
}

// 抓官網的當日即時班表，回傳 [{欄位: 文字}]。表格格式不對就丟例外，改用 TDX
async function kmaFetch(kind) {
  const res = await fetch(KMA_URL[kind], { headers: { 'User-Agent': 'Mozilla/5.0 kinmen-trip-helper' } });
  if (!res.ok) throw new Error(`官網 HTTP ${res.status}`);
  let page = await res.text();
  const at = page.indexOf('class="TableList"');
  page = at >= 0 ? page.slice(at) : '';
  const rows = [...page.matchAll(/<tr[^>]*>([\s\S]*?)<\/tr>/g)].map((r) =>
    [...r[1].matchAll(/<t[dh][^>]*>([\s\S]*?)<\/t[dh]>/g)].map((c) =>
      unescapeHtml(c[1].replace(/<[^>]+>/g, ' ')).split(/\s+/).filter(Boolean).join(' ')));
  if (!rows.length) throw new Error('官網找不到航班表格');
  const head = rows[0].map((h) => h.split(' ')[0]);
  const idx = {};
  for (const [k, kw] of Object.entries(KMA_COLS)) {
    head.forEach((h, i) => { if (h.includes(kw)) idx[k] = i; });
  }
  const sched = kind === 'dep' ? 'sched_dep' : 'sched_arr';
  if (!['date', 'airline', 'flight', 'airport', sched, 'remark'].every((k) => k in idx)) {
    throw new Error('官網航班表格式改變');
  }
  return rows.slice(1).filter((r) => r.length === head.length)
    .map((r) => Object.fromEntries(Object.entries(idx).map(([k, i]) => [k, r[i]])));
}

function normalizeKma(rows, kind, now) {
  const cn = (s) => (/^[一-鿿]+/.exec(s || '') ?? [''])[0]; // 「臺北Taipei」→「臺北」
  const nowYear = now.getUTCFullYear();
  const nowMonth = now.getUTCMonth() + 1;
  return rows.map((r) => {
    const mm = parseInt(r.date.slice(0, 2), 10);
    const dd = parseInt(r.date.slice(2, 4), 10);
    // 官網只寫月日；跨年時（12 月看到 1 月的班）推算年份
    const year = mm - nowMonth > 6 ? nowYear - 1 : nowMonth - mm > 6 ? nowYear + 1 : nowYear;
    const remark = r.remark.replace(/[A-Za-z][A-Za-z .]*$/, '').trim(); // 「離站DEPARTED」→「離站」
    const airline = KMA_AIRLINES[cn(r.airline)] ?? cn(r.airline);
    const airport = KMA_AIRPORTS[cn(r.airport)] ?? cn(r.airport);
    const [sched, actual] = kind === 'dep'
      ? [r.sched_dep ?? '', r.act_dep ?? '']
      : [r.sched_arr ?? '', r.act_arr ?? ''];
    const date = `${year}-${String(mm).padStart(2, '0')}-${String(dd).padStart(2, '0')}`;
    return flightRecord(date, airline, r.flight, airport, sched, actual, '', remark, '', r.booking || null);
  }).sort(byDateTime);
}

// 先用金門航空站官網；抓不到、格式改變或只剩舊資料時改用 TDX。回傳 [航班, meta]。
// 兩邊都只剩舊資料（或 TDX 也失敗）時，退回去用官網的舊資料
async function getFlights(env, kind, now, errors) {
  let kma = null; // 官網的舊資料，TDX 也不能用時才拿出來
  let kmaError;
  try {
    const { data: rows, meta } = await cached(env, 'kma_' + kind, TTL[kind], () => kmaFetch(kind));
    if (!rows?.length) throw new Error('官網沒有航班資料');
    kma = [normalizeKma(rows, kind, now), { ...meta, source: '金門航空站' }];
    if (!meta.stale) return kma; // 官網的新資料，直接用
    kmaError = meta.error;
  } catch (e) {
    kmaError = errText(e);
  }

  // 官網不能用（或只剩舊資料）→ 改試 TDX
  const path = '/v2/Air/FIDS/Airport/' + (kind === 'dep' ? 'Departure' : 'Arrival') + '/KNH';
  const name = kind === 'dep' ? 'departures' : 'arrivals';
  let flights;
  let meta;
  try {
    ({ data: flights, meta } = await cached(env, kind, TTL[kind], () => tdx(env, path)));
    flights = normalizeFlights(flights ?? [], kind);
  } catch (e) {
    if (kma) return kma;
    errors[name] = errText(e);
    return [[], null];
  }
  if (meta.stale && kma) return kma; // 兩邊都是舊資料，以官網為主
  return [flights, { ...meta, source: 'TDX', fallback_reason: kmaError }];
}

// ---------- 停飛風險 ----------

// 停飛風險燈號。只依官方資料觸發：濃霧特報、能見度、航班取消。
// 起霧推估、延誤不列入警告（推估只畫在時間軸上參考，延誤只顯示在統計）。
// 三項官方資料只要有一項抓不到又沒有其他警訊，就給灰燈「無法判斷」，不給綠燈
function analyze(dep, arr, obs, alerts, now) {
  const today = ymd(now);
  const todays = dep.filter((f) => f.date === today);
  const count = (s) => todays.filter((f) => f.status === s).length;
  const cancelled = count('cancelled');
  const arrCancelled = arr.filter((f) => f.date === today && f.status === 'cancelled').length;
  const vis = obs ? obs.visibility_km : null;
  const lowVis = vis !== null && vis < 1.6;
  const poorVis = vis !== null && vis < 5;

  // 三項官方資料有沒有確實拿到；只要有一項抓不到，就不能說「正常」
  const unknown = [];
  if (alerts === null) unknown.push('無法取得濃霧特報，無法確認');
  if (vis === null) unknown.push('無法取得能見度，無法確認');
  if (!todays.length) unknown.push('無法取得今天的航班資料，無法確認');

  let reasons = [];
  if (alerts?.length) reasons.push('氣象署對金門發布濃霧特報');
  if (poorVis) reasons.push(`金門目前能見度 ${obs.visibility_desc} 公里` + (lowVis ? '，低於起降標準參考值 1.6 公里' : ''));
  if (cancelled) reasons.push(`今天已有 ${cancelled} 班離境航班取消`);
  if (arrCancelled) reasons.push(`${arrCancelled} 班飛往金門的航班取消（飛機沒來，回程也會受影響）`);

  let level;
  let title;
  if (cancelled >= 2 || (cancelled && lowVis)) [level, title] = ['red', '停飛中'];
  else if (lowVis || alerts?.length || cancelled || arrCancelled) [level, title] = ['orange', '可能停飛'];
  else if (poorVis) [level, title] = ['yellow', '請留意'];
  else if (unknown.length) [level, title] = ['gray', '無法判斷']; // 沒有警訊，但資料不齊，不能當成正常
  else [level, title] = ['green', '正常'];

  const advice = {
    green: ['目前沒有濃霧特報、能見度良好、也沒有航班取消，照原計畫出發即可。'],
    gray: ['部分官方資料暫時抓不到，無法判斷今天是否會停飛。',
      '出發前請直接到航空公司或金門航空站官網確認航班狀態。'],
    yellow: ['能見度偏低，出發前再確認一次航班狀態。'],
    orange: ['盡快聯繫航空公司確認，或先登記後面航班的候補。',
      '若有台胞證，可評估小三通到廈門再飛臺灣的替代路線。',
      '隨時留意下方航班狀態變化。'],
    red: ['已有多班取消：立刻向航空公司辦理改票或候補，霧散後通常會加開班次。',
      '趕時間的話可考慮小三通（水頭碼頭 → 廈門五通）再從廈門轉機飛臺灣，需台胞證。',
      '下方有前往水頭碼頭、機場的公車資訊。'],
  }[level];
  if (!reasons.length) { // 沒有任何警訊：逐項說明確認了什麼、哪些沒抓到（沒抓到不能當成正常）
    reasons = [alerts !== null ? '沒有濃霧特報' : '無法取得濃霧特報，無法確認',
      vis !== null ? '能見度正常' : '無法取得能見度，無法確認',
      todays.length ? '今天沒有航班取消' : '無法取得今天的航班資料，無法確認'];
  } else { // 有警訊時，也讓使用者知道哪些資料沒抓到
    reasons.push(...unknown);
  }
  return {
    level, title, reasons, advice,
    stats: { departures: todays.length, cancelled, delayed: count('delayed'), done: count('done'), arr_cancelled: arrCancelled },
  };
}

// ---------- API ----------

export async function apiStatus(env) {
  const now = twNow();
  const errors = {};
  const meta = {};
  const [[dep, depMeta], [arr, arrMeta], obsRaw, fogRaw, fcRaw] = await Promise.all([
    getFlights(env, 'dep', now, errors),
    getFlights(env, 'arr', now, errors),
    safe('obs', () => cached(env, 'obs', TTL.obs,
      () => cwa(env, 'O-A0003-001', { StationId: KINMEN_STATION })), errors),
    safe('fog_alerts', () => cached(env, 'fog', TTL.fog, () => cwa(env, 'W-C0033-010')), errors),
    safe('forecast', () => cached(env, 'fcst', TTL.fcst,
      () => cwa(env, 'F-D0047-085', { LocationName: AIRPORT_TOWN })), errors),
  ]);
  meta.departures = depMeta;
  meta.arrivals = arrMeta;
  meta.obs = obsRaw.meta;
  meta.fog_alerts = fogRaw.meta;
  meta.forecast = fcRaw.meta;

  // 整理資料；alerts 是 null＝抓不到，[]＝確定沒有
  const obs = parseOrNull('obs', summarizeObs, obsRaw.data, meta, errors);
  const alerts = parseOrNull('fog_alerts', kinmenFogAlerts, fogRaw.data, meta, errors);
  const fcst = parseOrNull('forecast', summarizeForecast, fcRaw.data, meta, errors);
  for (const k of Object.keys(errors)) {
    if (meta[k] == null) delete meta[k];
  }
  for (const [k, m] of Object.entries(meta)) { // 有舊資料可用時，把錯誤一併告訴前端
    if (m?.error) errors[k] = m.error;
  }
  return {
    now: twIso(now), analysis: analyze(dep, arr, obs, alerts, now),
    departures: dep, arrivals: arr, obs, fog_alerts: alerts,
    forecast: fcst, meta, errors,
  };
}

// ---------- 未來日期的航班（TDX 定期航班時刻表） ----------
const WEEKDAY_KEYS = ['Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday', 'Sunday'];

// /api/schedule?date=YYYY-MM-DD → 那天金門進出的表定航班（格式跟 /api/status 的航班一樣）。
// 官網只有當天的即時班表，所以未來日期改用航空公司公布的定期班表：
// 每筆寫著有效期間和星期幾有飛。沒有加班機、也沒有即時狀態
export async function apiSchedule(env, query) {
  const day = parseYmd(query.get('date'));
  if (!day) throw new BadRequest('日期格式應為 YYYY-MM-DD');
  const today = dayOf(twNow());
  if (day < today || day > new Date(today.getTime() + 90 * DAY_MS)) throw new BadRequest('只能查今天到 90 天內的航班');
  const { data: rows, meta } = await cached(env, 'air_sched', TTL.air_sched, () => tdx(env,
    '/v2/Air/GeneralSchedule/Domestic',
    { $filter: "DepartureAirportID eq 'KNH' or ArrivalAirportID eq 'KNH'" }));
  const text = ymd(day);
  const weekday = WEEKDAY_KEYS[(day.getUTCDay() + 6) % 7]; // getUTCDay 星期日是 0，Python 的 weekday 星期一是 0
  // 同一個班號可能有新舊兩版（例如 11 月公告 10:20、12 月公告改成 10:15），留「比較新公告」的那筆
  const best = new Map();
  for (const r of rows) {
    if (!((r.ScheduleStartDate ?? '') <= text && text <= (r.ScheduleEndDate ?? '') && r[weekday])) continue;
    const key = `${r.FlightNumber}|${r.DepartureAirportID}|${r.ArrivalAirportID}`;
    if (!best.has(key) || r.ScheduleStartDate > best.get(key).ScheduleStartDate) best.set(key, r);
  }
  const result = {
    date: text, departures: [], arrivals: [], updated: meta.updated,
    last_date: rows.reduce((m, r) => ((r.ScheduleEndDate ?? '') > m ? r.ScheduleEndDate : m), ''),
  };
  for (const r of best.values()) {
    const kind = r.DepartureAirportID === 'KNH' ? 'departures' : 'arrivals';
    const airline = r.AirlineID ?? '';
    const number = r.FlightNumber.startsWith(airline) ? r.FlightNumber.slice(airline.length) : r.FlightNumber;
    const airport = kind === 'departures' ? r.ArrivalAirportID : r.DepartureAirportID;
    result[kind].push({
      date: text, flight: `${airline} ${number}`.trim(), airline: AIRLINES[airline] ?? airline,
      airport, airport_name: AIRPORTS[airport] ?? airport,
      // 離境看起飛時間、抵達看到達時間，跟官網班表一致
      scheduled: kind === 'departures' ? r.DepartureTime : r.ArrivalTime,
      // 另一端的時間：飛來金門的航班＝臺灣起飛時間；飛離金門的航班＝到臺灣的時間（小三通規劃用）
      other_time: kind === 'departures' ? r.ArrivalTime : r.DepartureTime,
      actual: '', estimated: '', gate: '', remark: '', label: '表定',
      status: 'planned', booking: null,
    });
  }
  for (const kind of ['departures', 'arrivals']) result[kind].sort((a, b) => cmp(a.scheduled, b.scheduled));
  return result;
}
