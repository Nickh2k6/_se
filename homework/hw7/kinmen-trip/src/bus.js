// 公車即時到站（/api/bus_realtime）：路線規劃裡要搭的公車，在上車站還要幾分鐘到
// 對應 hw3/server.py 的 api_bus_realtime、nearest_stop、bus_eta

import { BadRequest, cached, parsePoint, tdx } from './common.js';

const TDX_CITIES = new Set(['Taipei', 'NewTaipei', 'Taichung', 'Tainan', 'Kaohsiung', 'KinmenCounty']);
const BUS_STATUS = { 1: '尚未發車', 2: '交管不停靠', 3: '末班車已過', 4: '今日未營運' };

// 兩點的大約距離（公里），短距離用平面近似就夠了
function kmBetween(lat1, lng1, lat2, lng2) {
  const dx = (lng2 - lng1) * 111.32 * Math.cos(((lat1 + lat2) / 2) * Math.PI / 180);
  return Math.hypot(dx, (lat2 - lat1) * 110.57);
}

// 在一條路線的站序裡，找最接近 point 的站，回傳索引；200 公尺內找不到就比對站名開頭。
// 路線規劃的站名常常跟公車系統不同（例如「臺中國際機場」vs「臺中國際機場1月台」），所以以座標為主
function nearestStop(stops, point, name) {
  let best = null;
  let bestKm = 0.2;
  stops.forEach((s, i) => {
    const pos = s.StopPosition ?? {};
    if (point && pos.PositionLat != null) {
      const km = kmBetween(point[0], point[1], pos.PositionLat, pos.PositionLon);
      if (km < bestKm) [best, bestKm] = [i, km];
    }
  });
  if (best === null && name) {
    const i = stops.findIndex((s) => s.StopName.Zh_tw.startsWith(name));
    best = i >= 0 ? i : null;
  }
  return best;
}

// 快取的 key 只留文字、數字、底線和減號
export const safeKey = (s) => s.replace(/[^\p{L}\p{N}_-]/gu, '_');
// 網址路徑裡的路線名稱：連 !'()* 也編碼（跟 Python 的 quote(safe="") 一樣）
export const quotePath = (s) => encodeURIComponent(s).replace(/[!'()*]/g, (c) => '%' + c.charCodeAt(0).toString(16).toUpperCase());

function busEta(e) {
  const sec = e.EstimateTime;
  return {
    route: e.RouteName.Zh_tw,
    minutes: sec != null ? Math.floor(sec / 60) : null,
    status: BUS_STATUS[e.StopStatus] ?? '',
    next_bus: (e.NextBusTime || '').slice(11, 16),
  };
}

// /api/bus_realtime?city=&route=&board=名稱&board_at=緯度,經度&alight=名稱&alight_at=緯度,經度
// 回傳這路公車在上車站的即時到站。同一站兩個方向都會經過，所以用「上車站排在下車站前面」的方向
export async function apiBusRealtime(env, query) {
  const city = query.get('city') ?? '';
  const route = query.get('route') ?? '';
  if (!TDX_CITIES.has(city) || !route) throw new BadRequest('缺少縣市或路線');
  const boardAt = query.get('board_at') ? parsePoint(query.get('board_at')) : null;
  const alightAt = query.get('alight_at') ? parsePoint(query.get('alight_at')) : null;
  const key = safeKey(`${city}_${route}`);
  const pathRoute = quotePath(route);
  const { data: sor } = await cached(env, 'sor_' + key, 86400,
    () => tdx(env, `/v2/Bus/StopOfRoute/City/${city}/${pathRoute}`));

  // 找出上車站的站牌代碼（StopUID），以及要搭的方向
  let target = null;
  for (const x of sor ?? []) {
    if (x.RouteName.Zh_tw !== route) continue; // TDX 會順便回傳名稱相近的路線
    const i = nearestStop(x.Stops, boardAt, query.get('board'));
    const j = nearestStop(x.Stops, alightAt, query.get('alight'));
    if (i !== null && (j === null || i < j)) {
      target = { direction: x.Direction, stopUid: x.Stops[i].StopUID, stopName: x.Stops[i].StopName.Zh_tw };
      if (j !== null) break; // 上下車站都對到、順序也對，就是這個方向
    }
  }
  if (!target) return { found: false, eta: null, reason: '公車系統裡找不到這個站' };

  const filter = `StopUID eq '${target.stopUid.replaceAll("'", "''")}'`; // OData 字串裡的單引號要寫兩次
  let { data: eta, meta } = await cached(env, 'rt_' + safeKey(`${key}_${target.stopUid}`), 60,
    () => tdx(env, `/v2/Bus/EstimatedTimeOfArrival/City/${city}/${pathRoute}`, { $filter: filter }));
  if (meta.stale && Date.now() / 1000 - meta.updated > 300) eta = []; // 即時到站超過 5 分鐘就不準了，寧可顯示查不到
  const rows = (eta ?? [])
    .filter((e) => e.RouteName.Zh_tw === route && e.Direction === target.direction)
    .map(busEta)
    .sort((a, b) => (a.minutes === null) - (b.minutes === null) || (a.minutes ?? 0) - (b.minutes ?? 0));
  return { found: rows.length > 0, eta: rows[0] ?? null, stop: target.stopName, updated: meta.updated };
}
