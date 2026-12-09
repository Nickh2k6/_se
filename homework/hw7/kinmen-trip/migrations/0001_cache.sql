-- 快取資料表：一個 key 一筆，存最後一次抓到的資料（JSON 文字）和抓到的時間（Unix 秒數）
CREATE TABLE IF NOT EXISTS cache (
  key  TEXT PRIMARY KEY,
  ts   REAL NOT NULL,
  data TEXT NOT NULL
);
