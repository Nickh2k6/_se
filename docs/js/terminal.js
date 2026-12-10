// 假終端機：點一個指令，先打出指令，再一行一行重播實際跑出的輸出
// 每一頁用 data-runs 指定自己的輸出資料，例如 hw1-runs.js、hw5-runs.js
const root = document.querySelector('[data-terminal]');
if (root) {
  const { RUNS } = await import(`./${root.dataset.runs}`);
  startTerminal(root, RUNS);
}

function startTerminal(root, RUNS) {
  const screen = root.querySelector('[data-terminal-screen]');
  const picker = root.querySelector('[data-terminal-picker]');
  const readout = root.querySelector('[data-terminal-readout]');
  const calm = matchMedia('(prefers-reduced-motion: reduce)');

  // ---------- 產生指令按鈕 ----------
  const buttons = RUNS.map((run) => {
    const button = document.createElement('button');
    button.type = 'button';
    button.className = 'term__pick';
    button.textContent = run.label;
    button.setAttribute('aria-pressed', 'false');
    button.addEventListener('click', () => play(run));
    const item = document.createElement('li');
    item.append(button);
    picker.append(item);
    return button;
  });
  picker.hidden = false;

  // 依每一行開頭的符號分類，讓 CSS 上色：> 送出、< 收到、* 程式的判斷
  const lineKind = (text) => {
    if (text.startsWith('> ') || text === '>') return 'sent';
    if (text.startsWith('< ') || text === '<') return 'got';
    if (text.startsWith('* ')) return 'note';
    if (text.startsWith('Error:')) return 'error';
    // 測試的輸出：通過、失敗各一色，伺服器自己印的請求紀錄淡一點
    if (/^(ok|OK)$|[✓✔]|^\s*\d+ passed/.test(text)) return 'got';
    if (/✘|^\s*\d+ failed|^FAIL/.test(text)) return 'error';
    if (/^\d{2}\/\w{3}\/\d{4} /.test(text)) return 'note';
    return 'body';
  };

  const addLine = (text, kind) => {
    const line = document.createElement('span');
    line.className = `term__line term__line--${kind}`;
    line.textContent = text;
    screen.append(line, '\n');
    screen.scrollTop = screen.scrollHeight;
    return line;
  };

  // ---------- 播放：每次點新的指令就取消上一個 ----------
  let playId = 0;
  const wait = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

  async function play(run) {
    const id = ++playId;
    const still = () => id === playId;
    buttons.forEach((b, i) => b.setAttribute('aria-pressed', String(RUNS[i] === run)));
    screen.textContent = '';
    screen.setAttribute('aria-busy', 'true');
    readout.textContent = '執行中…';

    // 先打出指令；減少動態效果時直接整行顯示
    const cmdLine = addLine('$ ', 'cmd');
    if (calm.matches) {
      cmdLine.textContent += run.cmd;
    } else {
      for (const ch of run.cmd) {
        if (!still()) return;
        cmdLine.textContent += ch;
        await wait(14);
      }
      await wait(220);
    }

    // 有 load 的指令現場產生輸出；失敗時改用事先錄好的 lines
    let lines = run.lines;
    let note = run.note;
    if (run.load) {
      const pending = addLine('…', 'note');
      try {
        lines = await run.load();
        note = run.liveNote ?? note;
      } catch {
        note = run.fallbackNote ?? note;
      }
      if (!still()) return;
      pending.nextSibling?.remove();
      pending.remove();
    }

    // 再一行一行吐出輸出
    for (const text of lines) {
      if (!still()) return;
      addLine(text, run.kind ?? lineKind(text));
      if (!calm.matches) await wait(text.startsWith('<') || text.startsWith('>') ? 26 : 40);
    }
    if (!still()) return;
    screen.setAttribute('aria-busy', 'false');
    readout.textContent = note;
  }

  // ---------- 第一次捲到終端機時自動播放第一個指令 ----------
  const observer = new IntersectionObserver(([entry]) => {
    if (!entry.isIntersecting) return;
    observer.disconnect();
    play(RUNS[0]);
  }, { threshold: 0.4 });
  observer.observe(root);
}
