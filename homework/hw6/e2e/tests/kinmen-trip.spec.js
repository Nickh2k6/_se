import { expect, test } from '@playwright/test';

test.beforeEach(async ({ page }) => {
  // 固定前端時鐘，讓畫面和後端使用相同的班表日期。
  await page.clock.setFixedTime(new Date('2026-12-10T08:00:00+08:00'));
  // 讓瀏覽器走 HW3 原有的無地圖模式，避免依賴外部 CDN。
  await page.route('https://unpkg.com/**', (route) => route.abort());
});

test('首頁顯示後端計算的停飛燈號與取消航班', async ({ page }) => {
  await page.goto('/');

  await expect(page.getByRole('heading', { name: /金門交通助手/ })).toBeVisible();
  await expect(page.locator('#map')).toContainText('地圖元件載入失敗');
  await expect(page.getByTitle('停飛風險燈號')).toHaveText('可能停飛');
  await expect(page.locator('#now')).toContainText('能見度 3 公里');
  await expect(page.locator('#flights .fl').filter({ hasText: 'B7 8802' })).toContainText('取消');
});

test('搜尋航班號會篩選目前的清單', async ({ page }) => {
  await page.goto('/');
  const flights = page.locator('#flights');
  await expect(flights.locator('.fl')).toHaveCount(2);

  const search = page.getByPlaceholder('搜尋航班號');
  await search.fill('b78802');
  await expect(flights.locator('.fl')).toHaveCount(1);
  await expect(flights).toContainText('B7 8802');
  await search.fill('不存在');
  // HW3 找不到時會寫出使用者輸入的文字和目前的清單（離境／抵達）。
  await expect(flights).toContainText('沒有符合「不存在」的離境航班');
});

test('可以隱藏已起飛的航班，再切換到抵達清單', async ({ page }) => {
  await page.goto('/');
  const flights = page.locator('#flights');
  await expect(flights).toContainText('AE 1262');

  await page.getByRole('checkbox', { name: /隱藏已起飛/ }).check();
  await expect(flights.locator('.fl')).toHaveCount(1);
  await expect(flights).toContainText('B7 8802');
  await page.getByRole('button', { name: '抵達', exact: true }).click();
  await expect(flights.locator('.fl')).toHaveCount(1);
  await expect(flights).toContainText('AE 1261');
});

test('從金門出發可切換廈門與泉州的船班', async ({ page }) => {
  await page.goto('/');
  await expect(page.getByTitle('停飛風險燈號')).toBeVisible();
  const ferryResponse = page.waitForResponse((response) =>
    new URL(response.url()).pathname === '/api/ferry' && response.ok());
  await page.getByRole('button', { name: /小三通規劃/ }).click();
  await ferryResponse;

  const ferryView = page.locator('#ferryView');
  await expect(ferryView.getByRole('heading', { name: /小三通規劃/ })).toBeVisible();
  await ferryView.locator('[data-ferry="from"]').selectOption('KNH');
  const itinerary = ferryView.locator('.steps');
  await expect(itinerary).toContainText('09:30 新金祥龍');
  await expect(itinerary).toContainText('航程約 35 分');
  await ferryView.locator('[data-ferry="route"]').selectOption('KMQZ');
  await expect(itinerary).toContainText('09:50 八方輪');
  await expect(itinerary).toContainText('航程約 70 分');
});

test('重新整理後仍能在我的紀錄看到已收藏的航班', async ({ page }) => {
  await page.goto('/');
  const flight = page.locator('#flights .fl').filter({ hasText: 'AE 1262' });
  // 規劃按鈕出現時，機場設定已載入，收藏便能記錄完整航點。
  await expect(flight.getByRole('button', { name: /降落後怎麼走/ })).toBeVisible();
  await flight.getByTitle('加入我的紀錄').click();
  await expect(flight.getByTitle('從我的紀錄移除')).toBeVisible();
  await page.reload();

  await expect(flight.getByTitle('從我的紀錄移除')).toBeVisible();
  await page.getByTitle('我的紀錄', { exact: true }).click();
  await expect(page.locator('#recordView')).toContainText('AE 1262');
});

test('航班資料請求失敗時顯示提示', async ({ page }) => {
  await page.route('**/api/status', (route) => route.fulfill({
    status: 503,
    json: { error: '測試：暫時無法讀取航班' },
  }));
  await page.goto('/');

  await expect(page.locator('#banner')).toHaveText('無法取得資料：測試：暫時無法讀取航班');
});
