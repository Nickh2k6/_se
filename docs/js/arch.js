// hw5 architecture diagram: "post a message" moves a dot along the arrows; "rebuild containers" shows containers removed while the volume stays
// Note: SVG elements have no .hidden property, so the hidden attribute is toggled directly
const figure = document.querySelector('[data-arch]');
if (figure) startArch(figure);

function startArch(figure) {
  const packet = figure.querySelector('[data-packet]');
  const readout = figure.querySelector('[data-arch-readout]');
  const actions = figure.querySelector('[data-arch-actions]');
  const sendButton = figure.querySelector('[data-arch-send]');
  const rebuildButton = figure.querySelector('[data-arch-rebuild]');
  const node = (name) => figure.querySelector(`[data-node="${name}"]`);
  const calm = matchMedia('(prefers-reduced-motion: reduce)');
  const wait = (ms) => new Promise((resolve) => setTimeout(resolve, calm.matches ? Math.min(ms, 900) : ms));

  // The dot's position on each node (box centre)
  const spot = { browser: [66, 134], nginx: [236, 134], api: [406, 134], db: [576, 134], volume: [576, 278] };
  const moveTo = (name) => {
    const [x, y] = spot[name];
    packet.style.transform = `translate(${x}px, ${y}px)`;
  };
  const light = (name) => {
    figure.querySelectorAll('[data-node]').forEach((n) => n.classList.toggle('is-active', n.dataset.node === name));
  };

  // ---------- One message: browser → Nginx → Python → PostgreSQL → volume, then back ----------
  const SEND = [
    ['browser', '瀏覽器送出 POST /api/messages 到 127.0.0.1:8080，也就是 Nginx。'],
    ['nginx', 'Nginx 看到路徑開頭是 /api/，透過 web 網路轉給 api:8000。'],
    ['api', 'Python 檢查留言內容，透過 data 網路連到 db:5432。'],
    ['db', 'PostgreSQL 把留言和時間存進 messages 資料表。'],
    ['volume', '資料庫的檔案實際寫在 postgres_data 這個 volume 裡。'],
    ['api', 'Python 回 201，代表新增成功。'],
    ['browser', 'Nginx 把回應交回瀏覽器，留言列表跟著更新。'],
  ];

  let busy = false;
  const lock = (on) => {
    busy = on;
    sendButton.disabled = on;
    rebuildButton.disabled = on;
  };

  async function send() {
    if (busy) return;
    lock(true);
    packet.toggleAttribute('hidden', false);
    packet.classList.add('is-instant');
    moveTo('browser');
    await wait(30);
    packet.classList.remove('is-instant');
    for (const [name, text] of SEND) {
      moveTo(name);
      light(name);
      readout.textContent = text;
      await wait(1500);
    }
    light(null);
    packet.toggleAttribute('hidden', true);
    lock(false);
  }

  // ---------- Rebuild: down removes the three containers, up brings new ones back with the same volume ----------
  async function rebuild() {
    if (busy) return;
    lock(true);
    const services = ['nginx', 'api', 'db'].map(node);
    light('volume');
    services.forEach((n) => n.classList.add('is-down'));
    figure.classList.add('is-down');
    readout.textContent = 'docker compose down：三個容器和兩個網路都移除了，只剩 postgres_data。';
    await wait(2600);
    for (const name of ['db', 'api', 'nginx']) {
      node(name).classList.remove('is-down');
      light(name);
      readout.textContent = `docker compose up -d --wait：${name} 通過健康檢查。`;
      await wait(900);
    }
    figure.classList.remove('is-down');
    light('volume');
    readout.textContent = '新的容器掛回同一個 volume，剛才的留言還在。';
    await wait(1600);
    light(null);
    lock(false);
  }

  sendButton.addEventListener('click', send);
  rebuildButton.addEventListener('click', rebuild);
  actions.hidden = false;
}
