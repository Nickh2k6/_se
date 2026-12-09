// 步行沿著道路的路線（/api/walk）：地圖畫步行段用，步行分鐘數仍以 TDX 為準
// 對應 hw3/server.py 的 fetch_walk、api_walk
// TDX 的步行段只有起點、終點。改問 routing.openstreetmap.de（德國 FOSSGIS 協會架設，用 OpenStreetMap 的道路資料），
// 不用金鑰，但使用規則是：每秒最多 1 次、要帶明確的 User-Agent、網頁要標示資料來源和「回報地圖錯誤」連結

import { cached, httpJson, parsePoint } from './common.js';

const WALK_URL = 'https://routing.openstreetmap.de/routed-foot/route/v1/foot/';
const WALK_TTL = 30 * 86400; // 道路很少變，同樣的起訖點一個月內直接用上次的結果

let walkQueue = Promise.resolve(); // 同一個 Worker 實例裡的步行查詢排隊
let walkLastCall = 0;

// 問 FOSSGIS 兩點之間怎麼走路 → {path: [[緯度, 經度], ...], meters}
function fetchWalk(origin, dest) {
  const run = async () => {
    const wait = 1000 - (Date.now() - walkLastCall); // 間隔至少 1 秒（服務的使用規則）
    if (wait > 0) await new Promise((r) => setTimeout(r, wait));
    let d;
    try {
      // 這個服務的座標順序是「經度,緯度」
      d = await httpJson(`${WALK_URL}${origin[1]},${origin[0]};${dest[1]},${dest[0]}?overview=full&geometries=geojson`);
    } finally {
      walkLastCall = Date.now();
    }
    if (d.code !== 'Ok' || !d.routes?.length) throw new Error('查不到步行路徑');
    const r = d.routes[0];
    const round6 = (x) => Math.round(x * 1e6) / 1e6;
    return { path: r.geometry.coordinates.map(([lng, lat]) => [round6(lat), round6(lng)]), meters: Math.round(r.distance) };
  };
  const result = walkQueue.then(run, run);
  walkQueue = result.catch(() => {}); // 前一個失敗不影響後面排隊
  return result;
}

// /api/walk?from=緯度,經度&to=緯度,經度
export async function apiWalk(env, query) {
  const origin = parsePoint(query.get('from'));
  const dest = parsePoint(query.get('to'));
  const key = `walk_${origin[0]},${origin[1]}_${dest[0]},${dest[1]}`;
  const { data } = await cached(env, key, WALK_TTL, () => fetchWalk(origin, dest));
  return data;
}
