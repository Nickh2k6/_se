// 開車沿著道路的路線（/api/drive）：整趟行程的計程車選項用，網頁拿來畫路線、算車資和車程
// 對應 hw3/server.py 的 api_osrm("drive", …)；查詢、排隊、快取都和步行共用 walk.js 的 apiOsrm

import { apiOsrm } from './walk.js';

// /api/drive?from=緯度,經度&to=緯度,經度 → {path, meters, minutes（路上沒車時的車程）}
export const apiDrive = (env, query) => apiOsrm(env, 'drive', query);
