// 步行、開車沿著道路的路線：FOSSGIS 的 OSRM 路徑服務（共用的查詢排隊）＋ /api/walk
// 對應 hw3/server.py 的 fetch_osrm、api_osrm；/api/drive 在 drive.js
// TDX 的步行段只有起點、終點，計程車也沒有道路距離。改問 routing.openstreetmap.de（德國 FOSSGIS 協會架設，
// 用 OpenStreetMap 的道路資料），不用金鑰，但使用規則是：每秒最多 1 次、要帶明確的 User-Agent、
// 網頁要標示資料來源和「回報地圖錯誤」連結

import { cached, httpJson, parsePoint } from './common.js';

const OSRM_URL = {
  walk: 'https://routing.openstreetmap.de/routed-foot/route/v1/foot/',
  drive: 'https://routing.openstreetmap.de/routed-car/route/v1/driving/',
};
const OSRM_TTL = 30 * 86400; // 道路很少變，同樣的起訖點一個月內直接用上次的結果

let osrmQueue = Promise.resolve(); // 同一個 Worker 實例裡，步行和開車查詢一起排隊（同一個服務）
let osrmLastCall = 0;

// 問 FOSSGIS 兩點之間怎麼走路（kind="walk"）或開車（"drive"）→ {path: [[緯度, 經度], ...], meters, minutes}
function fetchOsrm(kind, origin, dest) {
  const run = async () => {
    const wait = 1000 - (Date.now() - osrmLastCall); // 間隔至少 1 秒（服務的使用規則）
    if (wait > 0) await new Promise((r) => setTimeout(r, wait));
    let d;
    try {
      // 這個服務的座標順序是「經度,緯度」
      d = await httpJson(`${OSRM_URL[kind]}${origin[1]},${origin[0]};${dest[1]},${dest[0]}?overview=full&geometries=geojson`);
    } finally {
      osrmLastCall = Date.now();
    }
    if (d.code !== 'Ok' || !d.routes?.length) throw new Error(kind === 'walk' ? '查不到步行路徑' : '查不到開車路線');
    const r = d.routes[0];
    const round6 = (x) => Math.round(x * 1e6) / 1e6;
    const out = { path: r.geometry.coordinates.map(([lng, lat]) => [round6(lat), round6(lng)]), meters: Math.round(r.distance) };
    if (kind === 'drive') out.minutes = Math.round(r.duration / 6) / 10; // 路上沒車時的車程（分鐘，一位小數）；塞車由網頁另外加
    return out;
  };
  const result = osrmQueue.then(run, run);
  osrmQueue = result.catch(() => {}); // 前一個失敗不影響後面排隊
  return result;
}

// /api/walk、/api/drive?from=緯度,經度&to=緯度,經度 → 沿著道路的路線
export async function apiOsrm(env, kind, query) {
  const origin = parsePoint(query.get('from'));
  const dest = parsePoint(query.get('to'));
  const key = `${kind}_${origin[0]},${origin[1]}_${dest[0]},${dest[1]}`;
  const { data } = await cached(env, key, OSRM_TTL, () => fetchOsrm(kind, origin, dest));
  return data;
}

// /api/walk：步行只用來畫線，步行分鐘數仍以 TDX 為準
export const apiWalk = (env, query) => apiOsrm(env, 'walk', query);
