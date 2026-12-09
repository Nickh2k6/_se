// 島上交通的地點搜尋（/api/places）：拿金門全部公車站牌當作可以搜尋的地點
// 對應 hw3/server.py 的 fetch_kinmen_places、api_places
// TDX 的觀光景點資料拿不到（回 404），但金門很多站牌就用景點命名（莒光樓、翟山坑道、陳景蘭洋樓…）。
// 站牌幾乎不會變，一天更新一次就好

import { TDX_BASE, cached, tdxGet } from './common.js';

const PLACES_TTL = 86400;
const SAME_PLACE_M = 1200; // 同名站牌相距多少公尺以內，算同一個地方（例如馬路兩側兩個方向的站牌、同一個村的幾個站）
const HUB_STOPS = ['金城車站', '山外車站', '沙美車站', '烈嶼車站', '金門大學', '古寧頭戰史館']; // 同名但不同地方時，用最近的這幾站來區分

// 兩個 [緯度, 經度] 之間的大約距離（公尺）；金門範圍很小，用平面近似就夠準
export function distanceM(a, b) {
  const dy = (a[0] - b[0]) * 111000;
  const dx = (a[1] - b[1]) * 111000 * Math.cos(a[0] * Math.PI / 180);
  return Math.hypot(dx, dy);
}

const round6 = (x) => Math.round(x * 1e6) / 1e6;

// 抓金門全部公車站牌 → [{name, lat, lng}]，同名又很近的合併成一個點
async function fetchKinmenPlaces(env) {
  const q = new URLSearchParams({ $format: 'JSON', $select: 'StopName,StopPosition', $top: '10000' });
  const rows = await tdxGet(env, `${TDX_BASE}/v2/Bus/Stop/City/KinmenCounty?${q}`);
  const groups = new Map(); // 名字 → [[[緯度, 經度], ...], ...]，每一組是同一個地方
  for (const r of rows) {
    const name = (r.StopName?.Zh_tw ?? '').trim();
    const pos = r.StopPosition ?? {};
    if (!name || pos.PositionLat == null) continue;
    const pt = [pos.PositionLat, pos.PositionLon];
    if (!groups.has(name)) groups.set(name, []);
    const clusters = groups.get(name);
    const near = clusters.find((c) => distanceM(c[0], pt) <= SAME_PLACE_M);
    if (near) near.push(pt);
    else clusters.push([pt]);
  }
  // 每一組取平均位置
  const centers = new Map();
  for (const [name, clusters] of groups) {
    centers.set(name, clusters.map((c) => [
      c.reduce((s, p) => s + p[0], 0) / c.length,
      c.reduce((s, p) => s + p[1], 0) / c.length,
    ]));
  }
  const hubs = HUB_STOPS.filter((h) => centers.has(h)).map((h) => [h, centers.get(h)[0]]);
  const places = [];
  for (const [name, pts] of centers) {
    for (const pt of pts) {
      let label = name;
      if (pts.length > 1 && hubs.length) { // 同名但在不同地方：加上「近 某某車站」
        let nearest = hubs[0];
        for (const h of hubs) if (distanceM(h[1], pt) < distanceM(nearest[1], pt)) nearest = h;
        label = `${name}（近${nearest[0]}）`;
      }
      places.push({ name: label, lat: round6(pt[0]), lng: round6(pt[1]) });
    }
  }
  places.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  return places;
}

// /api/places → 金門可以搜尋的地點（公車站牌）
export async function apiPlaces(env) {
  const { data: places, meta } = await cached(env, 'kinmen_places', PLACES_TTL, () => fetchKinmenPlaces(env));
  return { places, meta };
}
