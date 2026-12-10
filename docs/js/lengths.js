// hw10 第一屏的長短圖：一條是一章
// 指到一條，或用方向鍵移動，下面就寫出是哪一章、幾行；點下去或按 Enter 開始讀
// 沒有 JS 時圖照樣顯示，每一條本來就是連結；目錄在下面
const figure = document.querySelector('[data-lengths]');
if (figure) {
  const readout = figure.querySelector('[data-lengths-readout]');
  const idle = readout.textContent;
  const rows = [...figure.querySelectorAll('.lengths__plot')].map((svg) => [...svg.querySelectorAll('.len__bar')]);
  const bars = rows.flat();
  // 每一條在第幾組、第幾個，上下鍵要用
  const where = new Map();
  rows.forEach((row, r) => row.forEach((bar, c) => where.set(bar, [r, c])));

  const say = (bar) => {
    const d = bar.dataset;
    readout.textContent = `${d.label}　${d.title}。${d.kind}，${d.lines} 行。`;
  };

  // ---------- 鍵盤：整張圖只占一個 Tab 位置，方向鍵在章之間移動 ----------
  let active = bars[0];
  active.setAttribute('tabindex', '0');
  const moveTo = (bar) => {
    active.setAttribute('tabindex', '-1');
    active = bar;
    active.setAttribute('tabindex', '0');
    active.focus();
    say(active);
  };
  figure.addEventListener('keydown', (event) => {
    const [r, c] = where.get(document.activeElement) ?? [];
    if (r === undefined) return;
    const i = bars.indexOf(document.activeElement);
    let next;
    if (event.key === 'ArrowRight') next = bars[i + 1];
    else if (event.key === 'ArrowLeft') next = bars[i - 1];
    else if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
      const row = rows[r + (event.key === 'ArrowDown' ? 1 : -1)];
      next = row?.[Math.min(c, row.length - 1)];
    } else if (event.key === 'Home') next = bars[0];
    else if (event.key === 'End') next = bars[bars.length - 1];
    else return;
    event.preventDefault();
    if (next) moveTo(next);
  });
  figure.addEventListener('focusin', (event) => {
    const bar = event.target.closest('.len__bar');
    if (bar) say(bar);
  });
  // 焦點離開整張圖才換回說明，在圖裡移動時不要閃回去
  figure.addEventListener('focusout', (event) => {
    if (!figure.contains(event.relatedTarget)) readout.textContent = idle;
  });

  // ---------- 滑鼠和觸控 ----------
  figure.addEventListener('pointerover', (event) => {
    const bar = event.target.closest('.len__bar');
    if (bar) say(bar);
  });
  figure.addEventListener('pointerleave', () => {
    if (!figure.contains(document.activeElement)) readout.textContent = idle;
  });

  // ---------- 第一次捲到時，一組一組長出來 ----------
  if (!matchMedia('(prefers-reduced-motion: reduce)').matches) {
    figure.classList.add('is-waiting');
    const observer = new IntersectionObserver(([entry]) => {
      if (!entry.isIntersecting) return;
      observer.disconnect();
      figure.classList.remove('is-waiting');
    }, { threshold: 0.3 });
    observer.observe(figure);
  }
}
