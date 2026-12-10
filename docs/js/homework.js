// 十份作業的資料：星系用它決定軌道、大小和顏色
// kind：web＝網站、tool＝工具與流程、book＝書
// lines：該作業資料夾裡 git 追蹤的文字檔行數（不含資料檔與 package-lock），2026-12-10 統計
export const HOMEWORK = [
  { n: 1, kind: 'tool', lines: 1347, title: 'mycurl' },
  { n: 2, kind: 'web', lines: 1436, title: '校務系統（模擬）' },
  { n: 3, kind: 'web', lines: 4426, title: '金門交通助手' },
  { n: 4, kind: 'tool', lines: 33, title: 'Git 分支練習' },
  { n: 5, kind: 'tool', lines: 597, title: 'Docker 課堂留言板' },
  { n: 6, kind: 'tool', lines: 804, title: 'hw3 的三層測試' },
  { n: 7, kind: 'web', lines: 16491, title: '金門空品看板' },
  { n: 8, kind: 'tool', lines: 672, title: 'kinmen-aqi 套件' },
  { n: 9, kind: 'book', lines: 12914, title: 'AI Agent 入門書' },
  { n: 10, kind: 'book', lines: 28390, title: 'Lean 證明導讀' },
];

// 軌道半徑：hw1 在最內圈，每往外一份多 34
export const orbitRadius = (n) => 60 + 34 * n;

// 星球大小：用行數的對數，免得 hw10 大到蓋住別人
export const planetSize = (lines) => Math.max(3, 3 + 4.4 * (Math.log10(lines) - 1.5));

// 起始角度：用黃金角錯開，星球才不會排成一直線（和靜態 SVG 相同）
export const startAngle = (n) => ((20 + n * 137.508) * Math.PI) / 180;
