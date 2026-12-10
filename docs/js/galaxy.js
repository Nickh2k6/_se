// 3D 作業星系：只在寬螢幕、沒有開「減少動態效果」、支援 WebGL 時由 site.js 載入
import * as THREE from 'three';
import { OrbitControls } from 'three/addons/controls/OrbitControls.js';
import { CSS2DRenderer, CSS2DObject } from 'three/addons/renderers/CSS2DRenderer.js';
import { HOMEWORK, orbitRadius, planetSize, startAngle } from './homework.js';

// 把 CSS 變數（OKLCH 顏色）轉成 three.js 能用的顏色：畫一個像素再讀回 RGB
function cssColor(name) {
  const value = getComputedStyle(document.documentElement).getPropertyValue(name).trim();
  const ctx = document.createElement('canvas').getContext('2d', { willReadFrequently: true });
  ctx.fillStyle = value;
  ctx.fillRect(0, 0, 1, 1);
  const [r, g, b] = ctx.getImageData(0, 0, 1, 1).data;
  return new THREE.Color().setRGB(r / 255, g / 255, b / 255, THREE.SRGBColorSpace);
}

export function startGalaxy(figure) {
  const stage = figure.querySelector('[data-galaxy]');
  const readout = figure.querySelector('[data-readout]');
  const toggle = figure.querySelector('[data-loop-toggle]');
  // 3D 版可以拖曳，說明文字跟著改
  const defaultReadout = '拖曳可以轉動，點星球看那份作業。';
  readout.textContent = defaultReadout;

  // ---------- 場景、相機、算圖器 ----------
  const scene = new THREE.Scene();
  const camera = new THREE.PerspectiveCamera(30, 16 / 11, 10, 6000);
  // 從斜上方 25 度往下看，和靜態 SVG 的橢圓比例（0.42）一致
  const tilt = THREE.MathUtils.degToRad(25);
  const distance = 1150;
  camera.position.set(0, distance * Math.sin(tilt), distance * Math.cos(tilt));

  const renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true });
  renderer.setPixelRatio(Math.min(window.devicePixelRatio, 2));
  renderer.domElement.setAttribute('aria-hidden', 'true');
  stage.appendChild(renderer.domElement);

  // 標籤用 HTML 連結畫在畫布上方，可以用鍵盤 Tab 到
  const labelRenderer = new CSS2DRenderer();
  Object.assign(labelRenderer.domElement.style, { position: 'absolute', inset: '0', pointerEvents: 'none' });
  stage.appendChild(labelRenderer.domElement);

  // ---------- 拖曳旋轉（關掉縮放，避免攔住頁面捲動） ----------
  const controls = new OrbitControls(camera, renderer.domElement);
  controls.enableZoom = false;
  controls.enablePan = false;
  controls.enableDamping = true;
  controls.rotateSpeed = 0.5;
  controls.minPolarAngle = THREE.MathUtils.degToRad(20);
  controls.maxPolarAngle = THREE.MathUtils.degToRad(82);

  // ---------- 光線：中心的「太陽」照亮星球朝內的一面 ----------
  scene.add(new THREE.AmbientLight(0xffffff, 1.1));
  const sunLight = new THREE.PointLight(0xffffff, 2.2, 0, 0);
  scene.add(sunLight);
  const sun = new THREE.Mesh(new THREE.SphereGeometry(8, 32, 16), new THREE.MeshBasicMaterial({ color: cssColor('--color-ink-2') }));
  scene.add(sun);

  // ---------- 背景星點：數量少、不會動 ----------
  const starPositions = [];
  for (let i = 0; i < 360; i++) {
    const v = new THREE.Vector3().randomDirection().multiplyScalar(1800 + Math.random() * 1400);
    starPositions.push(v.x, v.y, v.z);
  }
  const starGeometry = new THREE.BufferGeometry();
  starGeometry.setAttribute('position', new THREE.Float32BufferAttribute(starPositions, 3));
  scene.add(new THREE.Points(starGeometry, new THREE.PointsMaterial({ color: cssColor('--color-muted'), size: 1.6, sizeAttenuation: false, transparent: true, opacity: 0.55 })));

  // ---------- 軌道與星球 ----------
  const kindColor = { web: cssColor('--color-web'), tool: cssColor('--color-tool'), book: cssColor('--color-book') };
  const ruleColor = cssColor('--color-rule');
  const planets = [];

  for (const hw of HOMEWORK) {
    const r = orbitRadius(hw.n);

    // 軌道線：一圈 128 個點
    const ring = [];
    for (let i = 0; i <= 128; i++) {
      const a = (i / 128) * Math.PI * 2;
      ring.push(new THREE.Vector3(Math.cos(a) * r, 0, Math.sin(a) * r));
    }
    scene.add(new THREE.Line(new THREE.BufferGeometry().setFromPoints(ring), new THREE.LineBasicMaterial({ color: ruleColor })));

    // 星球本體
    const size = planetSize(hw.lines);
    const mesh = new THREE.Mesh(
      new THREE.SphereGeometry(size, 40, 20),
      new THREE.MeshStandardMaterial({ color: kindColor[hw.kind], roughness: 0.85, metalness: 0 })
    );
    mesh.userData.n = hw.n;
    scene.add(mesh);

    // 標籤：外層給 CSS2DRenderer 定位，內層 <a> 往右偏移避開星球
    const holder = document.createElement('div');
    const label = document.createElement('a');
    label.className = 'planet-label';
    label.href = `#hw${hw.n}`;
    label.textContent = `hw${hw.n}`;
    label.style.pointerEvents = 'auto';
    label.style.display = 'inline-block';
    label.style.transform = `translate(calc(50% + ${Math.round(size) + 6}px), 0)`;
    label.setAttribute('aria-label', `hw${hw.n} ${hw.title}，${hw.lines.toLocaleString('en-US')} 行`);
    holder.appendChild(label);
    const labelObject = new CSS2DObject(holder);
    mesh.add(labelObject);

    // 開普勒第三定律的味道：越外圈轉越慢（hw1 約 30 秒一圈）
    const speed = 190 / Math.pow(r, 1.5);
    planets.push({ hw, mesh, label, r, angle: startAngle(hw.n), speed });
  }

  const placePlanets = () => {
    for (const p of planets) p.mesh.position.set(Math.cos(p.angle) * p.r, 0, Math.sin(p.angle) * p.r);
  };
  placePlanets();

  // ---------- 滑過星球：更新說明文字 ----------
  let active = null;
  const setActive = (p) => {
    if (active === p) return;
    if (active) active.label.classList.remove('is-active');
    active = p;
    if (p) {
      p.label.classList.add('is-active');
      readout.textContent = `hw${p.hw.n} ${p.hw.title}，${p.hw.lines.toLocaleString('en-US')} 行。點一下看介紹。`;
    } else {
      readout.textContent = defaultReadout;
    }
  };
  for (const p of planets) {
    p.label.addEventListener('pointerenter', () => setActive(p));
    p.label.addEventListener('pointerleave', () => setActive(null));
    p.label.addEventListener('focus', () => setActive(p));
    p.label.addEventListener('blur', () => setActive(null));
  }

  // 用射線判斷滑鼠下方是哪顆星球
  const raycaster = new THREE.Raycaster();
  const pointer = new THREE.Vector2();
  const meshes = planets.map((p) => p.mesh);
  const pick = (event) => {
    const rect = renderer.domElement.getBoundingClientRect();
    pointer.set(((event.clientX - rect.left) / rect.width) * 2 - 1, -((event.clientY - rect.top) / rect.height) * 2 + 1);
    raycaster.setFromCamera(pointer, camera);
    const hit = raycaster.intersectObjects(meshes)[0];
    return hit ? planets.find((p) => p.mesh === hit.object) : null;
  };
  renderer.domElement.addEventListener('pointermove', (e) => {
    const p = pick(e);
    setActive(p);
    renderer.domElement.style.cursor = p ? 'pointer' : '';
  });

  // 點擊（不是拖曳）星球就跳到清單裡那份作業
  let downAt = null;
  renderer.domElement.addEventListener('pointerdown', (e) => { downAt = { x: e.clientX, y: e.clientY }; });
  renderer.domElement.addEventListener('pointerup', (e) => {
    if (!downAt || Math.hypot(e.clientX - downAt.x, e.clientY - downAt.y) > 5) return;
    const p = pick(e);
    if (p) location.hash = `#hw${p.hw.n}`;
  });

  // ---------- 公轉的開關：看不到、滑鼠在上面、有焦點、按了暫停時都停 ----------
  const state = { seen: false, hover: false, focus: false, held: false, visible: !document.hidden };
  const orbiting = () => state.seen && state.visible && !state.hover && !state.focus && !state.held;
  const syncButton = () => {
    toggle.textContent = state.held ? '繼續公轉' : '暫停公轉';
    toggle.setAttribute('aria-pressed', String(state.held));
  };
  toggle.addEventListener('click', () => { state.held = !state.held; syncButton(); });
  stage.addEventListener('pointerenter', () => { state.hover = true; });
  stage.addEventListener('pointerleave', () => { state.hover = false; setActive(null); });
  stage.addEventListener('focusin', () => { state.focus = true; });
  stage.addEventListener('focusout', () => { state.focus = false; });
  document.addEventListener('visibilitychange', () => { state.visible = !document.hidden; wake(); });
  new IntersectionObserver(([entry]) => { state.seen = entry.isIntersecting; wake(); }).observe(stage);
  syncButton();

  // ---------- 尺寸跟著容器變 ----------
  const resize = () => {
    const { width, height } = stage.getBoundingClientRect();
    if (!width || !height) return;
    renderer.setSize(width, height, false);
    labelRenderer.setSize(width, height);
    camera.aspect = width / height;
    camera.updateProjectionMatrix();
  };
  new ResizeObserver(resize).observe(stage);

  // ---------- 動畫迴圈：畫面看不到時完全停止 ----------
  const clock = new THREE.Clock();
  let running = false;
  const frame = () => {
    if (!state.seen || !state.visible) { running = false; return; }
    const dt = Math.min(clock.getDelta(), 0.1);
    if (orbiting()) {
      for (const p of planets) p.angle += p.speed * dt;
      placePlanets();
    }
    controls.update();
    renderer.render(scene, camera);
    labelRenderer.render(scene, camera);
    requestAnimationFrame(frame);
  };
  function wake() {
    if (running || !state.seen || !state.visible) return;
    running = true;
    clock.getDelta();
    requestAnimationFrame(frame);
  }

  // 一切準備好才切換成 3D，失敗時保留原本的 SVG
  figure.classList.add('is-3d');
  resize();
  renderer.render(scene, camera);
  labelRenderer.render(scene, camera);
}
