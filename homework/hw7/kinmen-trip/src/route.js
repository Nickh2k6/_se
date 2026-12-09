// 路線規劃（/api/route）：降落後怎麼走、怎麼去機場，用 TDX MaaS 路線規劃
// 對應 hw3/server.py 的 api_route、ask_routes、summarize_route

import { BadRequest, MINUTE_MS, cached, parsePoint, pyRound, tdxGet, twNow, ymdhm } from './common.js';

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
  return { mode, [mode]: ymdhm(when), routes: routes.slice(0, ROUTE_MAX) };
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
