// hw7 的 72 小時色帶：從看板的公開 API 讀每小時 AQI，一小時畫一條
// 高度是 AQI、顏色是官方等級；缺資料的小時畫成虛線，不用前後的值補
const BOARD = 'https://kinmen-aqi.nickh2k6.workers.dev';
const figure = document.querySelector('[data-ribbon]');
if (figure) startRibbon(figure);

// 和看板相同的分級
const LEVELS = [
  { max: 50, key: 'good', name: '良好' },
  { max: 100, key: 'moderate', name: '普通' },
  { max: 150, key: 'usg', name: '對敏感族群不健康' },
  { max: 200, key: 'unhealthy', name: '對所有族群不健康' },
  { max: 300, key: 'very', name: '非常不健康' },
  { max: Infinity, key: 'hazard', name: '危害' },
];
const levelOf = (aqi) => LEVELS.find((l) => aqi <= l.max);

// 看板的時間是臺灣時間字串，例如 2026-12-08 01:00
const HOUR = 3600 * 1000;
const toMs = (text) => Date.parse(`${text.replace(' ', 'T')}:00+08:00`);
const twParts = (ms) => {
  const d = new Date(ms + 8 * HOUR);
  return { month: d.getUTCMonth() + 1, day: d.getUTCDate(), hour: d.getUTCHours() };
};
const label = (ms) => {
  const { month, day, hour } = twParts(ms);
  return `${month}/${day} ${String(hour).padStart(2, '0')}:00`;
};

async function startRibbon(figure) {
  const fallback = figure.querySelector('[data-ribbon-fallback]');
  const live = figure.querySelector('[data-ribbon-live]');
  const svg = figure.querySelector('[data-ribbon-svg]');
  const readout = figure.querySelector('[data-ribbon-readout]');
  const summary = figure.querySelector('[data-ribbon-summary]');

  // ---------- 讀資料：8 秒內沒回應就保留截圖 ----------
  let rows;
  try {
    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), 8000);
    const response = await fetch(`${BOARD}/api/hourly?hours=72`, { signal: controller.signal });
    clearTimeout(timer);
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    rows = (await response.json()).rows.filter((r) => r && typeof r.time === 'string');
    if (rows.length < 2) throw new Error('資料太少');
  } catch {
    readout.textContent = '現在讀不到看板的即時資料，這是 12 月 11 日凌晨的截圖。';
    return;
  }

  // ---------- 排出每一個小時，缺的那小時記成 null ----------
  const byTime = new Map(rows.map((r) => [toMs(r.time), r]));
  const first = toMs(rows[0].time);
  const last = toMs(rows[rows.length - 1].time);
  const hours = [];
  for (let t = first; t <= last; t += HOUR) {
    const row = byTime.get(t);
    hours.push({ t, aqi: row && typeof row.aqi === 'number' ? row.aqi : null });
  }

  // ---------- 畫圖：一小時 10 單位寬（長條 8，間隔 2） ----------
  const NS = 'http://www.w3.org/2000/svg';
  const STEP = 10, BAR = 8, PLOT = 200, TOP = 6, AXIS = 30;
  const width = hours.length * STEP - (STEP - BAR);
  const values = hours.filter((h) => h.aqi !== null).map((h) => h.aqi);
  const yMax = Math.max(100, Math.ceil(Math.max(...values) / 50) * 50);
  const base = TOP + PLOT;
  const y = (v) => base - (v / yMax) * PLOT;
  svg.setAttribute('viewBox', `0 0 ${width} ${base + AXIS}`);
  const make = (tag, attrs, parent = svg) => {
    const el = document.createElementNS(NS, tag);
    for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, v);
    parent.append(el);
    return el;
  };

  // 參考線：50（良好的上限）和 100（普通的上限）
  for (const v of [50, 100]) {
    if (v > yMax) continue;
    make('line', { class: 'ribbon__ref', x1: 0, x2: width, y1: y(v), y2: y(v) });
    make('text', { class: 'ribbon__tick', x: width, y: y(v) - 4, 'text-anchor': 'end' }).textContent = v;
  }

  // 長條：上端圓角，下端貼齊基線（用 clipPath 切掉圓角的下半）
  const clip = make('clipPath', { id: 'ribbon-clip' }, make('defs', {}));
  make('rect', { x: 0, y: 0, width, height: base }, clip);
  const bars = make('g', { 'clip-path': 'url(#ribbon-clip)' });
  const marks = hours.map((h, i) => {
    const x = i * STEP;
    if (h.aqi === null) {
      return make('rect', { class: 'ribbon__bar ribbon__bar--gap', x: x + 0.5, y: base - 14, width: BAR - 1, height: 13.5, rx: 2 }, bars);
    }
    const top = Math.min(y(h.aqi), base - 2);
    return make('rect', { class: `ribbon__bar ribbon__bar--${levelOf(h.aqi).key}`, x, y: top, width: BAR, height: base - top + 2, rx: 2 }, bars);
  });
  make('line', { class: 'ribbon__base', x1: 0, x2: width, y1: base, y2: base });

  // 每天 00:00 標日期
  hours.forEach((h, i) => {
    const { month, day, hour } = twParts(h.t);
    if (hour !== 0) return;
    make('line', { class: 'ribbon__ref', x1: i * STEP - 1, x2: i * STEP - 1, y1: base, y2: base + 6 });
    // 太靠右的日期改成靠右對齊，避免超出圖的邊界
    const nearEnd = i * STEP > width - 40;
    make('text', { class: 'ribbon__tick', x: nearEnd ? width : i * STEP + 2, y: base + 24, 'text-anchor': nearEnd ? 'end' : 'start' }).textContent = `${month}/${day}`;
  });

  // ---------- 文字摘要：最新一筆、最高、最低、缺幾小時 ----------
  const latest = [...hours].reverse().find((h) => h.aqi !== null);
  const peak = hours.reduce((a, b) => ((b.aqi ?? -1) > (a.aqi ?? -1) ? b : a));
  const missing = hours.filter((h) => h.aqi === null).length;
  summary.textContent = `最新一筆是 ${label(latest.t)}，AQI ${latest.aqi}，${levelOf(latest.aqi).name}。`
    + `這 ${hours.length} 小時最高 ${peak.aqi}（${label(peak.t)}，${levelOf(peak.aqi).name}），最低 ${Math.min(...values)}`
    + (missing ? `，有 ${missing} 小時缺資料。` : '。');
  const idle = '移到長條上，或聚焦後按左右鍵，看每小時的數字。';
  readout.textContent = idle;

  // ---------- 互動：滑鼠或左右鍵選一小時 ----------
  let current = -1;
  const pick = (i) => {
    if (current >= 0) marks[current].classList.remove('is-on');
    current = Math.max(0, Math.min(hours.length - 1, i));
    marks[current].classList.add('is-on');
    const h = hours[current];
    readout.textContent = h.aqi === null
      ? `${label(h.t)}，這小時沒有資料。`
      : `${label(h.t)}，AQI ${h.aqi}，${levelOf(h.aqi).name}。`;
  };
  const clear = () => {
    if (current >= 0) marks[current].classList.remove('is-on');
    current = -1;
    readout.textContent = idle;
  };
  svg.addEventListener('pointermove', (event) => {
    const box = svg.getBoundingClientRect();
    pick(Math.floor(((event.clientX - box.left) / box.width) * width / STEP));
  });
  svg.addEventListener('pointerleave', clear);
  svg.addEventListener('blur', clear);
  svg.addEventListener('keydown', (event) => {
    const moves = { ArrowLeft: -1, ArrowRight: 1, Home: -Infinity, End: Infinity };
    if (!(event.key in moves)) return;
    event.preventDefault();
    const from = current < 0 ? hours.length : current;
    pick(Number.isFinite(moves[event.key]) ? from + moves[event.key] : moves[event.key] < 0 ? 0 : hours.length - 1);
  });

  fallback.hidden = true;
  live.hidden = false;
  // 長條從基線長出來；減少動態效果時直接顯示
  if (!matchMedia('(prefers-reduced-motion: reduce)').matches) {
    svg.classList.add('is-growing');
    requestAnimationFrame(() => requestAnimationFrame(() => svg.classList.remove('is-growing')));
  }
}
