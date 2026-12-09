// 路線規劃（/api/route）：降落後怎麼走、怎麼去機場，用 TDX MaaS 路線規劃
// 對應 hw3/server.py 的 api_route、ask_routes、summarize_route

import { quotePath, safeKey } from './bus.js';
import { BadRequest, MINUTE_MS, cached, parsePoint, pyRound, tdx, tdxGet, twNow, ymdhm } from './common.js';
import { distanceM } from './places.js';

const ROUTING_URL = 'https://tdx.transportdata.tw/api/maas/routing';
const ROUTE_TTL = 600; // 同樣的起訖點和出發時間，10 分鐘內直接用上次的結果
// 起點、終點兩端最多各步行幾分鐘：15 和 30 分鐘各查一次再合併。
// 只用 30 分鐘，TDX 偏好「走 25 分鐘到遠處站牌、坐一班車不用轉乘」，不給「附近站牌上車再轉乘」；
// 只用 15 分鐘，地點離站牌遠、或那個時段附近站牌剛好沒車時會查不到。兩種都列出來，讓使用者比較步行時間
const WALK_LIMITS_MIN = [15, 30];
const ROUTE_MAX = 4; // 合併後最多列幾種走法

// TDX 回傳的地點 → {name, lat, lng, time}
function placeOf(p) {
  const loc = p.place.location ?? {};
  return { name: p.place.name ?? '', lat: loc.lat ?? null, lng: loc.lng ?? null, time: (p.time || '').slice(11, 16) };
}

// TDX 的一種走法 → 前端好用的格式：總時間、轉乘次數、票價、每一段
function summarizeRoute(r) {
  const legs = [];
  let fare = 0;
  for (const s of r.sections) {
    const t = s.transport ?? {};
    const leg = {
      type: s.type, mode: t.mode ?? s.type,
      from: placeOf(s.departure), to: placeOf(s.arrival),
      minutes: pyRound((s.travelSummary?.duration ?? 0) / 60),
      meters: pyRound(s.travelSummary?.length ?? 0),
    };
    if (s.type === 'transit') {
      Object.assign(leg, {
        name: t.shortName || t.name || '', long_name: t.longName ?? '',
        headsign: t.headsign ?? '', fare: t.fare ?? null,
        // 客運業者代碼開頭是縣市（例如 KIN_0807＝金門），查公車路線形狀要用
        city: AGENCY_CITY[(s.agency?.agency_id ?? '').slice(0, 3)] ?? null,
      });
      fare += t.fare || 0;
      // 經過的站：畫地圖用（TDX 沒有給路線形狀，就用站點連線）
      const mids = (s.intermediateStops ?? []).map((m) => placeOf(m.departure));
      leg.stops = [leg.from, ...mids, leg.to].filter((p) => p.lat !== null).map((p) => [p.lat, p.lng]);
      leg.stop_count = mids.length + 1;
    }
    legs.push(leg);
  }
  return {
    start: r.start_time.slice(11, 16), end: r.end_time.slice(11, 16), date: r.start_time.slice(0, 10),
    minutes: pyRound(r.travel_time / 60), transfers: r.transfers ?? 0,
    fare: fare || null, legs,
  };
}

// 'YYYY-MM-DDTHH:MM' → 臺灣時間 Date；格式不對回傳 null
function parseWhen(text) {
  const m = /^(\d{4})-(\d{1,2})-(\d{1,2})T(\d{1,2}):(\d{1,2})$/.exec(text || '');
  if (!m) return null;
  const d = new Date(Date.UTC(+m[1], +m[2] - 1, +m[3], +m[4], +m[5]));
  return d.getUTCMonth() === +m[2] - 1 && +m[4] < 24 && +m[5] < 60 ? d : null;
}

// 'YYYY-MM-DDTHH:MM:SS'
const ymdhms = (d) => d.toISOString().slice(0, 19);
const walkMinutes = (r) => r.legs.filter((l) => l.type === 'pedestrian').reduce((s, l) => s + l.minutes, 0);

// /api/route?from=緯度,經度&to=緯度,經度 再加上下面其中一個 → 最多 4 種走法
// - depart=YYYY-MM-DDTHH:MM：幾點出發（降落後怎麼走）
// - arrive=YYYY-MM-DDTHH:MM：幾點前要到（怎麼去機場）
export async function apiRoute(env, query) {
  const origin = parsePoint(query.get('from'));
  const dest = parsePoint(query.get('to'));
  const mode = query.get('arrive') ? 'arrive' : 'depart';
  let when = parseWhen(query.get(mode));
  if (!when) throw new BadRequest('時間格式應為 YYYY-MM-DDTHH:MM');
  const now = twNow();
  if (mode === 'depart') {
    if (when < now) when = new Date(now.getTime()); // 已經過去的出發時間改用現在
    // 出發時間往後對齊 5 分鐘：TDX 不接受比現在早的出發時間（例如 03:05:22 往前對齊成 03:05 會回 400）
    const minute = when.getUTCMinutes();
    const up = (5 - minute % 5) % 5 || (when.getUTCSeconds() || when.getUTCMilliseconds() ? 5 : 0);
    when = new Date(when.getTime() + up * MINUTE_MS);
    when.setUTCSeconds(0, 0);
  } else if (when < new Date(now.getTime() + 10 * MINUTE_MS)) {
    throw new BadRequest('要抵達的時間已經過了（或剩不到 10 分鐘），來不及規劃');
  } else {
    // 抵達時間往前對齊 5 分鐘（快取才用得上），只會更早到、不會遲到
    when.setUTCMinutes(when.getUTCMinutes() - when.getUTCMinutes() % 5, 0, 0);
  }
  const key = `route_${origin}_${dest}_${mode}_${ymdhm(when)}`;
  const { data } = await cached(env, key, ROUTE_TTL, () => planRoutes(env, origin, dest, mode, when, now),
    { allowStale: false });
  return data;
}

async function planRoutes(env, origin, dest, mode, when, now) {
  const routes = [];
  const seen = new Set();
  const errors = [];
  for (const walk of WALK_LIMITS_MIN) {
    let found;
    try {
      found = await askRoutes(env, origin, dest, mode, when, now, walk);
    } catch (e) {
      // TDX 在「這個步行上限內找不到走法」時常直接回 404，不是回空的結果；
      // 先記下來、繼續用下一個步行上限查，全部都失敗才把錯誤丟出去
      errors.push(e);
      continue;
    }
    for (const r of found) {
      // 兩次查詢常給出同一種走法：出發、抵達時間和搭的車都一樣就只留一個
      const same = JSON.stringify([r.date, r.start, r.end, r.legs.filter((l) => l.type === 'transit').map((l) => l.name ?? '')]);
      if (!seen.has(same)) {
        seen.add(same);
        routes.push(r);
      }
    }
  }
  if (errors.length === WALK_LIMITS_MIN.length) throw errors[0];
  if (mode === 'arrive') {
    // 越晚出發越好（還能準時到）
    const k = (r) => r.date + r.start;
    routes.sort((a, b) => (k(a) < k(b) ? 1 : k(a) > k(b) ? -1 : 0));
  } else {
    // 越早到的排越前面（TDX 給的順序不一定，曾把晚 30 分鐘到的排第一）；一樣時間到的，走比較少路的排前面
    const arrival = (r) => Date.parse(`${r.date}T${r.start}:00Z`) + r.minutes * MINUTE_MS;
    routes.sort((a, b) => arrival(a) - arrival(b) || walkMinutes(a) - walkMinutes(b));
  }
  const top = routes.slice(0, ROUTE_MAX);
  for (const r of top) { // 公車那幾段補上沿著道路的形狀，地圖才不會畫成站牌之間的直線
    for (const leg of r.legs) await addBusPath(env, leg);
  }
  return { mode, [mode]: ymdhm(when), routes: top };
}

// ---------- 公車沿著道路的形狀（TDX 公車路線線型） ----------
// TDX 路線規劃只給經過的站牌，沒有道路形狀；站牌之間直接連線會穿過房子、抄捷徑。
// 所以另外向 TDX 要整條公車路線的線型，截出「上車站到下車站」那一段給地圖畫

// 客運業者代碼的開頭 → TDX 的縣市代碼（例如 KIN_0807 是金門、TPE_0303 是臺北）
const AGENCY_CITY = {
  KIN: 'KinmenCounty', TPE: 'Taipei', NWT: 'NewTaipei', TXG: 'Taichung', TNN: 'Tainan', KHH: 'Kaohsiung',
};
const SHAPE_TTL = 86400; // 路線線型幾乎不會變，一天更新一次
const SHAPE_NEAR_M = 300; // 上下車站離線型超過這個距離，就當作對不上（可能是另一個方向或另一條支線）

// 'LINESTRING(118.41 24.44,118.42 24.45)' → [[24.44, 118.41], ...]（TDX 是先經度、後緯度）
function parseLinestring(wkt) {
  const nums = (wkt || '').match(/-?\d+(?:\.\d+)?/g) ?? [];
  const pts = [];
  for (let i = 0; i + 1 < nums.length; i += 2) pts.push([Number(nums[i + 1]), Number(nums[i])]);
  return pts;
}

// 點 p 投影到線段 a→b 上：回傳 [距離公尺, 在線段上的比例 0～1, 投影點]。範圍很小，用平面近似
function projectM(p, a, b) {
  const k = 111000 * Math.cos(p[0] * Math.PI / 180); // 這個緯度上，經度 1 度大約幾公尺
  const [ax, ay] = [(a[1] - p[1]) * k, (a[0] - p[0]) * 111000];
  const [bx, by] = [(b[1] - p[1]) * k, (b[0] - p[0]) * 111000];
  const [dx, dy] = [bx - ax, by - ay];
  const seg2 = dx * dx + dy * dy;
  const t = seg2 === 0 ? 0 : Math.max(0, Math.min(1, -(ax * dx + ay * dy) / seg2));
  const q = [a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])];
  return [Math.hypot(ax + t * dx, ay + t * dy), t, q];
}

function lineLengthM(pts) {
  let sum = 0;
  for (let i = 0; i + 1 < pts.length; i++) sum += distanceM(pts[i], pts[i + 1]);
  return sum;
}

// 從一條路線線型截出「上車站 → 下車站」那段，回傳 [點列, 長度公尺]；對不上回傳 null。
// 同一條路可能經過同一個地方兩次（環狀線、去回走同一條路），所以上車位置每個候選都試，
// 下車位置一定要在上車位置之後，最後挑最短的那一段
function clipShape(line, board, alight) {
  if (line.length < 2) return null;
  // 離上車站夠近的線段，連續的一串只留最近的那一個，當作一個上車候選
  const starts = [];
  let run = null;
  for (let i = 0; i + 1 < line.length; i++) {
    const [d, t, q] = projectM(board, line[i], line[i + 1]);
    if (d <= SHAPE_NEAR_M) {
      if (run === null || d < run.d) run = { i, d, t, q };
    } else if (run !== null) { // 離開了上車站附近，這一串結束
      starts.push(run);
      run = null;
    }
  }
  if (run !== null) starts.push(run);
  let best = null;
  for (const s of starts) {
    // 在上車位置之後，找離下車站最近的位置
    let end = null;
    for (let i = s.i; i + 1 < line.length; i++) {
      const [d, t, q] = projectM(alight, line[i], line[i + 1]);
      if (i === s.i && t < s.t) continue; // 同一段但在上車位置前面
      if (end === null || d < end.d) end = { d, i, q };
    }
    if (end === null || end.d > SHAPE_NEAR_M) continue;
    const pts = [board, s.q, ...line.slice(s.i + 1, end.i + 1), end.q, alight];
    const length = lineLengthM(pts);
    if (best === null || length < best[1]) best = [pts, length];
  }
  return best;
}

// TDX 公車路線線型 → [[[緯度, 經度], ...], ...]，每個方向／支線一條
async function fetchShapes(env, city, route) {
  const rows = await tdx(env, `/v2/Bus/Shape/City/${city}/${quotePath(route)}`, { $select: 'RouteName,Geometry' });
  // TDX 會順便回傳名稱相近的路線（例如「藍1往金城繞環保局」），只留名稱完全一樣的
  return rows.filter((r) => r.RouteName?.Zh_tw === route).map((r) => parseLinestring(r.Geometry));
}

// 替一段公車補上沿著道路的點列 leg.path；查不到或對不上就不加，地圖照舊用站牌連線
async function addBusPath(env, leg) {
  if (leg.mode !== 'Bus' || !leg.city || !leg.name) return;
  if (leg.from.lat === null || leg.to.lat === null) return;
  let shapes;
  try {
    ({ data: shapes } = await cached(env, 'shape_' + safeKey(`${leg.city}_${leg.name}`), SHAPE_TTL,
      () => fetchShapes(env, leg.city, leg.name)));
  } catch {
    return;
  }
  const board = [leg.from.lat, leg.from.lng];
  const alight = [leg.to.lat, leg.to.lng];
  let best = null;
  for (const line of shapes) {
    const cut = clipShape(line, board, alight);
    if (cut && (best === null || cut[1] < best[1])) best = cut;
  }
  // 截出來的路比站牌連線長太多，代表對錯方向或支線，寧可不用。
  // （TDX 給公車段的距離都是 0，只能拿站牌連線比；實測正常的情況是 1.0～1.2 倍）
  const stopsM = lineLengthM(leg.stops ?? []);
  if (best && best[1] <= stopsM * 1.8 + 500) {
    leg.path = best[0].map((p) => [Math.round(p[0] * 1e6) / 1e6, Math.round(p[1] * 1e6) / 1e6]);
  }
}

// 用某個步行上限（分鐘）問 TDX，回傳能用的走法（已整理成前端格式，還沒排序）
async function askRoutes(env, origin, dest, mode, when, now, walk) {
  const limit = ymdhm(when);
  const nowText = ymdhm(now);
  let ask = when; // 實際拿去問 TDX 的時間
  const routes = [];
  for (let attempt = 0; attempt < 2; attempt++) {
    const params = new URLSearchParams({
      origin: `${origin[0]},${origin[1]}`, destination: `${dest[0]},${dest[1]}`, gc: '1.0', top: '3',
      transit: '3,4,5,6,7,8,9', transfer_time: '0,60',
      // TDX 的參數名稱：出發是 depart、抵達是 arrival（試過 arrive 會回 400）
      [mode === 'arrive' ? 'arrival' : 'depart']: ymdhms(ask),
      first_mile_mode: '0', first_mile_time: String(walk),
      last_mile_mode: '0', last_mile_time: String(walk),
    });
    let d;
    try {
      d = await tdxGet(env, `${ROUTING_URL}?${params}`);
      if (d.result !== 'success') throw new Error('TDX 路線規劃回傳失敗');
    } catch (e) {
      if (attempt === 0) throw e;
      break; // 第二次（挪時間再問）失敗：保留第一次查到的
    }
    const raw = d.data?.routes ?? [];
    for (const r of raw) {
      const start = (r.start_time ?? '').slice(0, 16);
      const end = (r.end_time ?? '').slice(0, 16);
      if (mode === 'depart' && start < limit) continue; // TDX 常給比出發時間早 10 多分鐘的走法（那班車已經開走了），不能用
      if (mode === 'arrive' && (end > limit || start < nowText)) continue; // 會遲到的、或要在過去就出發的走法不能用
      try {
        routes.push(summarizeRoute(r));
      } catch { /* 格式不對的那一種走法就略過 */ }
    }
    if (mode === 'depart') {
      if (routes.length >= 2 || attempt === 1) break;
      // TDX 的「指定出發時間」也不嚴格：問 10:00 出發，常只給 09:47 出發的走法（全被上面濾掉）。
      // 能用的不到 2 種時，改問晚 10 分鐘再查一次，通常就會給出 10:00 之後才出發的走法
      ask = new Date(when.getTime() + 10 * MINUTE_MS);
      continue;
    }
    if (routes.length || !raw.length || attempt === 1) break;
    // TDX 的「指定抵達時間」不嚴格：要 10:20 到，常給 10:31 才到的走法（大概沒算最後走進機場那段）。
    // 全部都遲到時，把時間往前挪「最晚那條遲到的分鐘數」，再問一次（最多多問一次）
    const lateMin = Math.max(...raw.filter((r) => r.end_time)
      .map((r) => (Date.parse(r.end_time.slice(0, 19) + 'Z') - when.getTime()) / MINUTE_MS));
    ask = new Date(when.getTime() - Math.ceil(lateMin / 5) * 5 * MINUTE_MS);
    if (!(lateMin > 0) || ask < new Date(now.getTime() + 10 * MINUTE_MS)) break; // 挪了之後已經來不及，就不用再問
  }
  return routes;
}
