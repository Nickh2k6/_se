import { defineConfig, devices } from '@playwright/test';

const PORT = 3100;
const python = process.platform === 'win32' ? 'python' : 'python3';

export default defineConfig({
  testDir: './tests',
  reporter: [['list'], ['html', { open: 'never' }]],
  use: {
    baseURL: `http://127.0.0.1:${PORT}`,
    headless: true,
    trace: 'retain-on-failure',
    screenshot: 'only-on-failure',
  },
  projects: [{ name: 'chromium', use: { ...devices['Desktop Chrome'] } }],
  // 啟動套用固定測試資料的 HW3 伺服器。
  webServer: {
    command: `${python} ../hw3_fixture.py ${PORT}`,
    url: `http://127.0.0.1:${PORT}/`,
    reuseExistingServer: false,
  },
});
