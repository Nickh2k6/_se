// hw4 commit graph: show the commits one step at a time; with no JS, the final full picture stays visible
const figure = document.querySelector('[data-gitgraph]');
if (figure) startGraph(figure);

function startGraph(figure) {
  const steps = [...figure.querySelectorAll('[data-gitgraph-steps] > li')];
  const controls = figure.querySelector('[data-gitgraph-controls]');
  const prev = figure.querySelector('[data-gitgraph-prev]');
  const next = figure.querySelector('[data-gitgraph-next]');
  const play = figure.querySelector('[data-gitgraph-play]');
  const count = figure.querySelector('[data-gitgraph-count]');
  const calm = matchMedia('(prefers-reduced-motion: reduce)');
  const last = steps.length - 1;

  // Read the "0-6" range in data-show
  const shown = [...figure.querySelectorAll('[data-show]')].map((el) => {
    const [from, to] = el.dataset.show.split('-').map(Number);
    return { el, from, to };
  });
  // Read data-moves "0:120,62 3:260,142": from step 0 at (120,62), from step 3 at (260,142)
  const movers = [...figure.querySelectorAll('[data-moves]')].map((el) => ({
    el,
    moves: el.dataset.moves.split(' ').map((part) => {
      const [step, xy] = part.split(':');
      const [x, y] = xy.split(',').map(Number);
      return { step: Number(step), x, y };
    }),
  }));

  let current = last;

  // ---------- Draw one step: show what should appear, put the branch tags in place ----------
  function show(step) {
    current = step;
    for (const { el, from, to } of shown) el.classList.toggle('is-hidden', step < from || step > to);
    for (const { el, moves } of movers) {
      const spot = moves.filter((m) => m.step <= step).pop() || moves[0];
      el.style.transform = `translate(${spot.x}px, ${spot.y}px)`;
    }
    steps.forEach((li, i) => { li.hidden = i !== step; });
    count.textContent = `${step + 1} / ${steps.length}`;
    prev.disabled = step === 0;
    next.disabled = step === last;
  }

  // ---------- Autoplay: advance one step every 2.2 seconds, stop at the end ----------
  let timer = null;
  const stop = () => {
    clearInterval(timer);
    timer = null;
    play.textContent = '播放';
    play.setAttribute('aria-pressed', 'false');
  };
  const start = () => {
    if (current === last) show(0);
    play.textContent = '暫停';
    play.setAttribute('aria-pressed', 'true');
    timer = setInterval(() => {
      show(current + 1);
      if (current >= last) stop();
    }, 2200);
  };

  prev.addEventListener('click', () => { stop(); show(Math.max(0, current - 1)); });
  next.addEventListener('click', () => { stop(); show(Math.min(last, current + 1)); });
  play.addEventListener('click', () => (timer ? stop() : start()));

  controls.hidden = false;
  figure.classList.add('is-stepped');

  // Reduced motion: show the final picture, let the visitor press "next"; otherwise autoplay from step 1 the first time it's scrolled into view
  if (calm.matches) {
    show(last);
    return;
  }
  show(0);
  const observer = new IntersectionObserver(([entry]) => {
    if (!entry.isIntersecting) return;
    observer.disconnect();
    start();
  }, { threshold: 0.5 });
  observer.observe(figure);
}
