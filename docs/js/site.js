// 首頁的互動：決定要不要載入 3D 星系，並讀取 hw7 的即時 AQI

// ---------- 3D 星系：寬螢幕、沒開減少動態效果、支援 WebGL 才載入 ----------
const figure = document.querySelector('.galaxy');
const wide = matchMedia('(min-width: 60rem)').matches;
const calm = matchMedia('(prefers-reduced-motion: reduce)').matches;

function hasWebGL() {
  try {
    return !!document.createElement('canvas').getContext('webgl2');
  } catch {
    return false;
  }
}

if (figure && wide && !calm && hasWebGL()) {
  // 動態載入：手機或關掉動畫的人完全不用下載 three.js
  import('./galaxy.js')
    .then(({ startGalaxy }) => startGalaxy(figure))
    .catch((error) => console.warn('3D 星系載入失敗，改用靜態圖', error));
}

// ---------- 即時 AQI：讀 hw7 看板的公開 API ----------
const aqiValue = document.querySelector('[data-aqi-value]');
const aqiCaption = document.querySelector('[data-aqi-caption]');
const BOARD = 'https://kinmen-aqi.nickh2k6.workers.dev';

async function loadAqi() {
  try {
    const response = await fetch(`${BOARD}/api/latest`);
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    const data = await response.json();
    const obs = data.observation;
    if (!obs || typeof obs.aqi !== 'number') throw new Error('沒有觀測資料');

    aqiValue.textContent = obs.aqi;
    // 用 textContent 組說明文字，不直接塞 HTML
    aqiCaption.textContent = `金門測站 ${obs.time} 的 AQI，空氣品質${obs.status}。數字由 hw7 看板的 API 即時讀取。`;
    const link = document.createElement('a');
    link.href = BOARD;
    link.textContent = '到看板看預報';
    aqiCaption.append(' ', link);
  } catch (error) {
    aqiCaption.textContent = '現在讀不到即時數字，可能是看板暫時沒有回應。';
    const link = document.createElement('a');
    link.href = BOARD;
    link.textContent = '直接打開看板';
    aqiCaption.append(' ', link);
  }
}

if (aqiValue && aqiCaption) loadAqi();
