# 金門交通助手（Cloudflare Workers 版）

hw3「金門交通助手」的線上版本，架在 **Cloudflare Workers** 上，任何人用瀏覽器就能打開，不用在自己電腦跑伺服器。

網址：<https://kinmen-trip.nickh2k6.workers.dev>

功能說明見 [hw3/README.md](../../hw3/README.md)。這份 README 只寫部署相關的事。

## 和 hw3 的關係

| | hw3（原版） | 這裡（線上版） |
|---|---|---|
| 網頁 | `hw3/public/index.html` | `public/index.html`（複製過來的，內容相同） |
| 後端 | `server.py`（Python） | `src/*.js`（JavaScript，邏輯照 server.py 改寫） |
| 快取 | `cache/` 資料夾 | Cloudflare D1 資料庫的 `cache` 資料表 |
| 金鑰 | `.env` | Cloudflare 的 Secrets（`wrangler secret`） |
| 小三通船班表 | 伺服器每 12 小時自動下載航港局 PDF | `public/data/ships/`，**每月手動更新**（見下方） |

Cloudflare Workers 只能跑 JavaScript，所以後端改寫了一份。網頁前端完全沒改，呼叫的 `/api/...` 和回傳格式都跟 Python 版一樣。

**改 hw3 的網頁或後端時，這裡也要跟著改**，再重新部署。

## 檔案

```
kinmen-trip/
├── wrangler.toml            Worker 設定（名稱、靜態檔案、D1 資料庫）
├── migrations/0001_cache.sql  D1 快取資料表
├── data/alternatives.json   機場、碼頭座標、小三通航線（從 hw3/data 複製）
├── public/
│   ├── index.html           網頁（從 hw3/public 複製）
│   └── data/ships/          小三通每月船班表（hw3/ships.py 產生的 JSON）
└── src/
    ├── index.js             收到網址時分派給哪個 API
    ├── common.js            臺灣時間、快取、TDX 與氣象署連線
    ├── flights.js           /api/status（航班、停飛燈號）、/api/schedule（表定航班）
    ├── weather.js           天氣整理、/api/weather（各航點天氣）
    ├── ferry.js             /api/alternatives、/api/ferry（小三通）
    ├── places.js            /api/places（地點搜尋）
    ├── route.js             /api/route（路線規劃）
    ├── bus.js               /api/bus_realtime（公車即時到站）
    ├── walk.js              /api/walk（步行沿著道路的路線，問 FOSSGIS；查詢排隊和快取步行、開車共用）
    └── drive.js             /api/drive（計程車的開車路線，問 FOSSGIS）
```

這個資料夾沒有自己的 `package.json`，`npx wrangler` 會用上一層 hw7 安裝好的 wrangler。以下指令都在 `hw7/kinmen-trip/` 裡執行；hw7 還沒 `npm install` 過的話，先在 hw7 執行一次。

## 本機測試

1. 建立本機用的金鑰檔（已被 `.gitignore` 排除，不會進 git）：

   ```bash
   cp ../../hw3/.env .dev.vars
   ```

2. 第一次要建立本機資料庫的資料表：

   ```bash
   npx wrangler d1 migrations apply kinmen-trip --local
   ```

3. 啟動，打開 <http://localhost:8787>：

   ```bash
   npx wrangler dev --port 8787
   ```

## 部署

第一次部署（已完成，記錄下來以便重做）：

```bash
npx wrangler d1 create kinmen-trip            # 把印出的 database_id 貼進 wrangler.toml
npx wrangler d1 migrations apply kinmen-trip --remote
npx wrangler deploy
npx wrangler secret bulk .dev.vars            # 上傳 TDX_CLIENT_ID、TDX_CLIENT_SECRET、CWA_API_KEY
```

之後改了程式或網頁，只要：

```bash
npx wrangler deploy
```

## 每月更新小三通船班表

Workers 不能執行 `pdftotext`，沒辦法自己讀航港局的 PDF，所以船班表要在自己電腦更新。航港局通常在月底公布下個月的班表，每月 20 日以後做一次：

```bash
python3 ../../hw3/ships.py
cp ../../hw3/data/ships/*.json public/data/ships/
npx wrangler deploy
```

忘了更新的話，那個月的小三通會顯示「航港局還沒公布」，其他功能不受影響。

## 遇到的問題

- **快取放哪裡**：Workers 沒有可以寫入的硬碟，每個實例的記憶體也隨時會被回收。改用兩層：先看記憶體，再看 D1。D1 是所有實例共用的，重新部署也還在；免費方案每天可寫 10 萬筆，這個網站用不到那麼多。
- **TDX 限流的排隊**：Python 版用一把鎖讓所有 TDX 請求排隊、間隔 1.5 秒。Workers 會同時開好幾個實例，排隊只在同一個實例內有效；靠快取擋掉大部分重複請求。
- **Python 和 JavaScript 的四捨五入不同**：Python 的 `round(2.5)` 是 2（進到偶數），JavaScript 的 `Math.round(2.5)` 是 3。路線的分鐘數會差 1，所以寫了 `pyRound` 照 Python 的規則算。
- **時區**：Worker 的時鐘是 UTC。程式把時間加 8 小時後一律用 `getUTC*` 讀，讀出來就是臺灣時間。
- **公車路線沿著道路畫**：TDX 路線規劃沒有道路形狀，`route.js` 另外查公車路線線型、截出搭乘那一段（做法見 hw3 README 的「TDX 路線規劃沒有道路形狀」）。快取 key 是 `shape_縣市_路線`，一天更新一次。
- **步行、計程車路線沿著道路畫**：`walk.js` 問 FOSSGIS 的步行路徑服務，`drive.js` 問開車路線；兩種查詢在同一個 Worker 實例內一起排隊、間隔 1 秒，結果存 D1 一個月。實測 FOSSGIS 不會擋 Cloudflare 的連線。
- **擔心政府網站擋 Cloudflare**：部署前不確定金門航空站官網、氣象署、TDX 會不會擋 Cloudflare 的連線。實測三個都能連；萬一以後官網擋了，航班會自動改用 TDX 的資料。
