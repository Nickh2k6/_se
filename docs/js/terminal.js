// Fake terminal: click a command, it types the command, then replays the real output line by line
// Each page names its own output data with data-runs (e.g. hw1-runs.js, hw5-runs.js)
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

    if (calm.matches) {
      // 減少動態效果：一次顯示完
      addLine(`$ ${run.cmd}`, 'cmd');
      run.lines.forEach((text) => addLine(text, lineKind(text)));
    } else {
      // 先一個字一個字打出指令
      const cmdLine = addLine('$ ', 'cmd');
      for (const ch of run.cmd) {
        if (!still()) return;
        cmdLine.textContent += ch;
        await wait(14);
      }
      await wait(220);
      // 再一行一行吐出輸出
      for (const text of run.lines) {
        if (!still()) return;
        addLine(text, lineKind(text));
        await wait(text.startsWith('<') || text.startsWith('>') ? 26 : 40);
      }
    }
    if (!still()) return;
    screen.setAttribute('aria-busy', 'false');
    readout.textContent = run.note;
  }

  // ---------- 第一次捲到終端機時自動播放第一個指令 ----------
  const observer = new IntersectionObserver(([entry]) => {
    if (!entry.isIntersecting) return;
    observer.disconnect();
    play(RUNS[0]);
  }, { threshold: 0.4 });
  observer.observe(root);
}
