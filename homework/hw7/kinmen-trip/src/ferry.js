// 小三通：替代方案（/api/alternatives）與指定日期的船班（/api/ferry）
// 對應 hw3/server.py 的 api_alternatives、api_ferry，以及 hw3/ships.py 的 day_schedule

import ALTERNATIVES from '../data/alternatives.json';
import { BadRequest, TTL, cached, dayOf, parseYmd, safe, tdx, twNow, ymd } from './common.js';

// 小三通航程（分鐘）：TDX 航線說明寫「航程約30分鐘」「航程70分鐘」，抓不到時用這個
const CROSSING_MIN = { KMXM: 30, KMQZ: 70 };
const DAY_MS = 86400 * 1000;

// 每次都複製一份，免得改到共用的原始資料
export function loadAlternatives() {
  return structuredClone(ALTERNATIVES);
}

// ---------- 船班表 ----------
// 航港局每月公告的船班表（hw3/ships.py 解析好的 JSON）放在 public/data/ships/YYYY-MM.json，
// Worker 透過 ASSETS 讀取；同一個月讀過就記在記憶體
const shipMonths = new Map();

async function loadShipMonth(env, month) {
  if (shipMonths.has(month)) return shipMonths.get(month);
  const res = await env.ASSETS.fetch(new Request(`https://assets.local/data/ships/${month}.json`));
  const data = res.ok ? await res.json() : null; // 404＝航港局還沒公布那個月
  shipMonths.set(month, data);
  return data;
}

// 回傳 { sched: 那天的班次, month: 那個月的資料 }；沒有那個月時兩個都是 null。
// 有那個月、但那天欄位對不上（停航、加班船）時，sched 是 null
async function daySchedule(env, routeId, day) {
  const text = ymd(day);
  const month = await loadShipMonth(env, text.slice(0, 7));
  const r = month?.routes?.[routeId];
  if (!r) return { sched: null, month: null };
  return { sched: r.days?.[text] ?? null, month: { ...r, source: month.source } };
}

// TDX 的小三通航線（航程、票價），以航線代碼為鍵
async function tdxShipRoutes(env, errors) {
  const { data } = await safe('ship_routes', () => cached(env, 'ship_routes', TTL.ship_routes,
    () => tdx(env, '/v3/Ship/Route')), errors);
  return Object.fromEntries((data?.Routes ?? []).map((r) => [r.RouteID, r]));
}

// 替代方案：小三通（航港局船班表 + TDX 航線票價），也附上地圖用的機場、碼頭座標
export async function apiAlternatives(env) {
  const alt = loadAlternatives();
  const errors = {};
  const today = twNow();
  for (const s of alt.ships) { // 把今天的班次放進去
    const { sched, month } = await daySchedule(env, s.route_id, today);
    s.departures = sched?.outbound ?? [];
    s.phones = month?.phones ?? [];
    s.pdf = month?.pdf ?? null;
    s.schedule_loaded = month !== null;
  }
  const routes = await tdxShipRoutes(env, errors);
  for (const s of alt.ships) {
    const r = routes[s.route_id];
    if (r) {
      s.tdx_description = r.Description ?? null;
      s.tdx_price = r.TicketPriceDescription?.Zh_tw ?? null;
    }
  }
  alt.errors = errors;
  return alt;
}

// /api/ferry?date=YYYY-MM-DD → 那天小三通兩條航線的去程（金門出發）、回程（回金門）船班
export async function apiFerry(env, query) {
  const day = parseYmd(query.get('date'));
  if (!day) throw new BadRequest('日期格式應為 YYYY-MM-DD');
  const today = dayOf(twNow());
  if (day < today || day > new Date(today.getTime() + 90 * DAY_MS)) throw new BadRequest('只能查今天到 90 天內的船班');

  const alt = loadAlternatives();
  const errors = {};
  const routes = await tdxShipRoutes(env, errors);
  const out = [];
  for (const s of alt.ships) {
    const rid = s.route_id;
    const { sched, month } = await daySchedule(env, rid, day);
    const r = routes[rid] ?? {};
    const m = /航程約?\s*(\d+)\s*分/.exec(r.Description ?? '');
    let status = 'ok';
    if (month === null) status = 'not_published'; // 航港局還沒公布那個月
    else if (sched === null) status = 'irregular'; // 那天有停航或加班船，表格對不上，請看原始 PDF
    out.push({
      route_id: rid, name: s.name, pier: s.pier, port: s.port,
      requires: s.requires ?? null, then: s.then ?? null,
      crossing_min: m ? Number(m[1]) : CROSSING_MIN[rid] ?? null,
      price: r.TicketPriceDescription?.Zh_tw ?? null,
      status,
      outbound: sched?.outbound ?? [], // 金門（水頭）開船時間
      inbound: sched?.inbound ?? [], // 對岸開回金門的開船時間
      phones: month?.phones ?? [], pdf: month?.pdf ?? null,
    });
  }
  return { date: ymd(day), routes: out, errors };
}
