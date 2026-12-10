// hw7 準確度比較：切換指標時，四條長條換成該指標的數字
// 數字寫在 HTML 每一列的 data-* 上（取自 hw7 README 的結果表），沒有 JS 時顯示平均誤差
const figure = document.querySelector('[data-acc]');
if (figure) startAccuracy(figure);

function startAccuracy(figure) {
  const tabs = [...figure.querySelectorAll('[data-metric]')];
  const rows = [...figure.querySelectorAll('.acc__row')];
  const explain = figure.querySelector('[data-acc-explain]');

  // 三個誤差指標共用同一把尺（0 到 50.4），切換時長度可以直接比；百分比用 0 到 100
  const METRICS = {
    mae: { better: 'low', domain: 50.4, unit: '', text: '平均誤差：平均每天差了幾點，越短越好。' },
    rmse: { better: 'low', domain: 50.4, unit: '', text: 'RMSE：和平均誤差類似，但大錯扣得比較重，越短越好。' },
    level: { better: 'high', domain: 100, unit: '%', text: '等級猜對：猜中良好、普通這類等級的比例，越長越好。' },
    bigmae: { better: 'low', domain: 50.4, unit: '', text: '變動日誤差：只看比前一天變動 30 以上的 138 天，平均差幾點，越短越好。' },
    dir: { better: 'high', domain: 100, unit: '%', text: '漲跌方向猜對：變動日裡猜對漲或跌的比例，越長越好。「明天＝今天」永遠猜不變，所以是 0%。' },
  };

  function show(key) {
    const m = METRICS[key];
    const values = rows.map((row) => Number(row.dataset[key]));
    const best = m.better === 'low' ? Math.min(...values) : Math.max(...values);
    rows.forEach((row, i) => {
      const v = values[i];
      row.querySelector('.acc__bar').style.setProperty('--w', String(v / m.domain));
      const cell = row.querySelector('[data-acc-value]');
      cell.textContent = `${row.dataset[key]}${m.unit}`;
      if (v === best) {
        const mark = document.createElement('em');
        mark.className = 'acc__best';
        mark.textContent = '最好';
        cell.append(' ', mark);
      }
    });
    tabs.forEach((tab) => {
      const on = tab.dataset.metric === key;
      tab.setAttribute('aria-selected', String(on));
      tab.tabIndex = on ? 0 : -1;
    });
    explain.textContent = m.text;
  }

  // ---------- 分頁按鈕：點選或用左右鍵切換 ----------
  tabs.forEach((tab, i) => {
    tab.addEventListener('click', () => show(tab.dataset.metric));
    tab.addEventListener('keydown', (event) => {
      const step = { ArrowRight: 1, ArrowLeft: -1 }[event.key];
      if (!step) return;
      event.preventDefault();
      const next = tabs[(i + step + tabs.length) % tabs.length];
      next.focus();
      show(next.dataset.metric);
    });
  });
  figure.querySelector('[data-acc-tabs]').hidden = false;
  show('mae');
}
