// 金門交通助手 — Cloudflare Worker（hw3/server.py 的 JavaScript 版）
// /api/* 回傳 JSON；其他路徑由 public/ 靜態檔案提供（網頁和 hw3 的 public/index.html 相同）

import { BadRequest, errText } from './common.js';
import { apiBusRealtime } from './bus.js';
import { apiDrive } from './drive.js';
import { apiAlternatives, apiFerry } from './ferry.js';
import { apiSchedule, apiStatus } from './flights.js';
import { apiPlaces } from './places.js';
import { apiRoute } from './route.js';
import { apiWalk } from './walk.js';
import { apiWeather } from './weather.js';

// 網址路徑 → 處理函式。query 是網址參數（URLSearchParams，每個參數用 get 取第一個值）
const ROUTES = {
  '/api/status': (env) => apiStatus(env),
  '/api/weather': (env) => apiWeather(env),
  '/api/places': (env) => apiPlaces(env),
  '/api/schedule': (env, query) => apiSchedule(env, query),
  '/api/route': (env, query) => apiRoute(env, query),
  '/api/bus_realtime': (env, query) => apiBusRealtime(env, query),
  '/api/walk': (env, query) => apiWalk(env, query),
  '/api/drive': (env, query) => apiDrive(env, query),
  '/api/alternatives': (env) => apiAlternatives(env),
  '/api/ferry': (env, query) => apiFerry(env, query),
};

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (!url.pathname.startsWith('/api/')) return env.ASSETS.fetch(request);
    const handler = ROUTES[url.pathname];
    if (!handler) return json({ error: '找不到這個 API' }, 404);
    try {
      return json(await handler(env, url.searchParams));
    } catch (e) {
      if (e instanceof BadRequest) return json({ error: e.message }, 400); // 參數錯誤
      console.error(url.pathname, e);
      let msg = errText(e);
      if (msg.includes('429')) msg = 'TDX 查詢太頻繁，請過一分鐘再試';
      return json({ error: msg }, 500);
    }
  },
};

function json(obj, status = 200) {
  return new Response(JSON.stringify(obj), {
    status,
    headers: { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' },
  });
}
