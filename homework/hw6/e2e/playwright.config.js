import { defineConfig, devices } from '@playwright/test';

// 瀏覽器和測試伺服器共用同一個本機連接埠。
const PORT = 3100;
// Windows 使用 python，其他系統使用 python3 啟動後端。
const python = process.platform === 'win32' ? 'python' : 'python3';
// CI 是自動執行測試的環境，例如 GitHub Actions。CI 變數有值時採用背景模式。
const isCi = Boolean(process.env.CI);

export default defineConfig({
  // 從設定檔所在位置往下找 tests/，例如 kinmen-trip.spec.js。
  testDir: './tests',
  // 終端機逐項列出結果，另存 HTML 報告供 npm run report 手動開啟。
  reporter: [['list'], ['html', { open: 'never' }]],
  use: {
    // 測試寫 page.goto('/') 時，Playwright 會用這個網址組成完整路徑。
    baseURL: `http://127.0.0.1:${PORT}`,
    // 本機會開啟 Chromium 視窗並將操作放慢約兩秒，CI 則在背景以正常速度執行。
    headless: isCi,
    launchOptions: { slowMo: isCi ? 0 : 2000 },
    // 測試失敗時保留操作記錄與畫面截圖，方便找出出錯步驟。
    trace: 'retain-on-failure',
    screenshot: 'only-on-failure',
  },
  // 使用 Chromium 跑這組測試，套用桌面版 Chrome 的視窗大小等設定。
  projects: [{ name: 'chromium', use: { ...devices['Desktop Chrome'] } }],
  webServer: {
    // 跑測試前啟動 HW3 的測試伺服器，使用固定的航班、天氣和船班資料。
    command: `${python} ../hw3_fixture.py ${PORT}`,
    // 等首頁回應後再開始測試，避免瀏覽器先打開一個尚未啟動的網站。
    url: `http://127.0.0.1:${PORT}/`,
    // 每次都由 Playwright 啟動伺服器。如果這個網址已有服務在跑，就報錯。
    reuseExistingServer: false,
  },
});
