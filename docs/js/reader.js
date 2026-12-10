// 閱讀器：網址是 read.html?book=hw9&ch=ch07
// 從 GitHub 讀那一章的 Markdown，用 marked 轉成 HTML、DOMPurify 清乾淨，再放進頁面
import { marked } from 'https://cdn.jsdelivr.net/npm/marked@18.4.1/lib/marked.esm.js';
import DOMPurify from 'https://cdn.jsdelivr.net/npm/dompurify@3.5.1/dist/purify.es.mjs';
import { BOOKS, REPO_RAW, REPO_TREE } from './books.js';

const params = new URLSearchParams(location.search);
const bookId = params.get('book') in BOOKS ? params.get('book') : 'hw9';
const book = BOOKS[bookId];
const index = Math.max(0, book.chapters.findIndex((c) => c.file === params.get('ch')));
const chapter = book.chapters[index];
const link = (c) => `read.html?book=${bookId}&ch=${c.file}`;

const body = document.querySelector('[data-reader-body]');
const list = document.querySelector('[data-reader-chapters]');
const drawer = document.querySelector('[data-reader-drawer]');
const pager = document.querySelector('[data-reader-pager]');
const source = document.querySelector('[data-reader-source]');

// ---------- 目錄：這一章標成目前位置 ----------
document.querySelector('[data-reader-book]').textContent = `目錄　${bookId}：${book.title}`;
document.querySelector('[data-reader-intro]').href = book.intro;
// 章很多的書（hw10）照 README 分組，每組一個小標和自己的清單
const groupLists = (book.groups ?? []).map((name) => {
  const item = document.createElement('li');
  item.className = 'reader__group';
  item.innerHTML = '<p class="reader__group-name"></p><ol class="reader__chapters"></ol>';
  item.querySelector('p').textContent = name;
  list.append(item);
  return item.querySelector('ol');
});
for (const c of book.chapters) {
  const item = document.createElement('li');
  const a = document.createElement('a');
  a.href = link(c);
  a.innerHTML = '<span class="reader__label"></span><span class="reader__title"></span>';
  a.querySelector('.reader__label').textContent = c.label;
  a.querySelector('.reader__title').textContent = c.title;
  if (c === chapter) a.setAttribute('aria-current', 'page');
  item.append(a);
  (groupLists[c.group] ?? list).append(item);
}
// 目錄很長時，把目前這章捲到目錄框中間
const toc = document.querySelector('.reader__toc');
const current = list.querySelector('[aria-current]');
if (current && toc.scrollHeight > toc.clientHeight) toc.scrollTop = current.offsetTop - toc.clientHeight / 2;
// 窄螢幕預設收起目錄，免得一打開就要捲過整份清單
if (matchMedia('(max-width: 56rem)').matches) drawer.open = false;

// ---------- 上一章、下一章 ----------
const prev = book.chapters[index - 1];
const next = book.chapters[index + 1];
const prevLink = document.querySelector('[data-reader-prev]');
const nextLink = document.querySelector('[data-reader-next]');
if (prev) { prevLink.href = link(prev); prevLink.textContent = `上一章：${prev.label} ${prev.title}`; } else prevLink.remove();
if (next) { nextLink.href = link(next); nextLink.textContent = `下一章：${next.label} ${next.title}`; } else nextLink.remove();

document.title = `${chapter.label} ${chapter.title}｜${bookId} ${book.title}｜黃信惟的現代軟體工程作業`;
const path = `${book.dir}/${chapter.file}.md`;
source.innerHTML = '這一章直接讀自 GitHub 上的 <a></a>。';
source.querySelector('a').href = REPO_TREE + path;
source.querySelector('a').textContent = path;

// ---------- 書裡的相對連結 ----------
// 把 ./010-Nicomachus.md 這種路徑算成 repo 裡的完整路徑，再決定連去哪裡
function resolve(href) {
  const [relative, hash] = href.split('#');
  const parts = `${book.dir}/${chapter.file}`.split('/').slice(0, -1);
  for (const piece of relative.split('/')) {
    if (piece === '..') parts.pop();
    else if (piece && piece !== '.') parts.push(piece);
  }
  return { path: parts.join('/'), hash: hash ? `#${hash}` : '' };
}
function rewrite(href) {
  const { path, hash } = resolve(href);
  // 連到同一本書的別章：在閱讀器裡開
  const target = book.chapters.find((c) => `${book.dir}/${c.file}.md` === path);
  if (target) return link(target);
  // 連到書的 README：回介紹頁
  if (path === `${book.dir}/README.md`) return book.intro;
  // 連到書外的專案（hw10 的 lean-minilib）：改連原始專案
  for (const [prefix, base] of Object.entries(book.external ?? {})) {
    if (path.startsWith(prefix)) return base + path.slice(prefix.length) + hash;
  }
  return REPO_TREE + path + hash;
}

// ---------- 讀取並排版 ----------
body.innerHTML = `<p class="reader__status">正在讀取 ${chapter.label}…</p>`;
try {
  const response = await fetch(REPO_RAW + path);
  if (!response.ok) throw new Error(`HTTP ${response.status}`);
  const html = DOMPurify.sanitize(marked.parse(await response.text()));
  body.innerHTML = html;

  // 寬的表格和程式碼放進可以左右捲的框，鍵盤也能捲
  body.querySelectorAll('table').forEach((table) => {
    const box = document.createElement('div');
    box.className = 'reader__scroll';
    box.tabIndex = 0;
    table.replaceWith(box);
    box.append(table);
  });
  body.querySelectorAll('pre').forEach((pre) => { pre.tabIndex = 0; });
  // 相對連結和圖片：換成網站上或 GitHub 上真的找得到的位址
  body.querySelectorAll('a[href]').forEach((a) => {
    const href = a.getAttribute('href');
    if (/^([a-z]+:|#)/i.test(href)) return;
    a.href = rewrite(href);
  });
  body.querySelectorAll('img[src]').forEach((img) => {
    const src = img.getAttribute('src');
    if (!/^[a-z]+:/i.test(src)) img.src = REPO_RAW + resolve(src).path;
  });
  // 書裡的外部連結另開分頁
  body.querySelectorAll('a[href^="http"]').forEach((a) => { a.target = '_blank'; a.rel = 'noopener'; });
  pager.hidden = false;
} catch {
  body.innerHTML = '<h1></h1><p class="reader__status">現在讀不到這一章，可能是網路或 GitHub 暫時沒有回應。可以直接到 <a></a> 讀。</p>';
  body.querySelector('h1').textContent = `${chapter.label}　${chapter.title}`;
  const a = body.querySelector('a');
  a.href = REPO_TREE + path;
  a.textContent = 'GitHub 上的原始檔';
}
