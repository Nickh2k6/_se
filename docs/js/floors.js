// hw9 的五層樓圖：第一次捲到時，從地基一層一層往上蓋
// 沒有 JS 或減少動態效果時，整棟直接顯示
const figure = document.querySelector('[data-floors]');
if (figure && !matchMedia('(prefers-reduced-motion: reduce)').matches) {
  figure.classList.add('is-waiting');
  const observer = new IntersectionObserver(([entry]) => {
    if (!entry.isIntersecting) return;
    observer.disconnect();
    figure.classList.remove('is-waiting');
  }, { threshold: 0.3 });
  observer.observe(figure);
}
