# HW6｜金門交通助手的三層測試

這份作業測試 [HW3 的金門交通助手](../hw3/README.md)。三層測試都使用 HW3 的程式，從單一函式、伺服器回應一路測到使用者在瀏覽器看到的畫面。

| 測試層級 | 檢查範圍 | 測試數 |
| --- | --- | --- |
| [單元測試](test_hw3_unit.py) | 直接呼叫 Python 函式，檢查能見度門檻、官方資料缺漏、濃霧特報、航班取消與預計時間。 | 8 |
| [系統測試](test_hw3_api.py) | 啟動 HW3 的 Python 伺服器並送出實際 HTTP 請求，檢查首頁、航班與天氣資料、船班，以及日期錯誤的回應。 | 7 |
| [瀏覽器測試](e2e/tests/kinmen-trip.spec.js) | 用 Playwright 操作 Chromium，檢查停飛燈號、航班搜尋、隱藏已起飛航班、小三通航線切換、收藏與失敗提示。 | 6 |

單元測試直接確認兩班離境航班取消會亮紅燈。系統測試用一班取消、能見度 3 公里的組合，確認 `/api/status` 回傳「可能停飛」。瀏覽器測試接著確認首頁顯示該燈號和取消的航班。

## 執行測試

### 單元測試與系統測試

需要 Python 3.10 以上，測試只用 Python 標準函式庫。在 `homework/hw6` 裡可以直接執行下列指令。

```bash
python3 -m unittest discover -v
```

在 `homework/hw6` 裡，可用 `python3 -m unittest -v test_hw3_unit` 只跑單元測試，或用 `python3 -m unittest -v test_hw3_api` 只跑系統測試。兩者都會逐筆印出測試情境、輸入、預期和實際結果。

如果目前在 `_se` 專案根目錄，則用 `-s` 指定從哪個資料夾尋找測試。

```bash
python3 -m unittest discover -s homework/hw6 -p 'test_*.py' -v
```

系統測試會自動在 `127.0.0.1` 選一個暫用連接埠，完成後關閉伺服器。

### 瀏覽器測試

第一次執行時，先在 `homework/hw6/e2e` 安裝專案指定的 Playwright 套件和它所需的 Chromium。若你已經在 `e2e`，可以直接從 `npm ci` 開始。

```bash
cd e2e
npm ci
npx playwright install chromium
```

安裝完成後，每次都在 `e2e` 執行測試。

```bash
npm test
```

在本機桌面執行時，Chromium 視窗會自動打開。Playwright 會放慢瀏覽器操作，讓你看到輸入航班號、切換船班和收藏等步驟。測試完成後，視窗會自動關閉。

Playwright 會自動在 `127.0.0.1:3100` 啟動測試伺服器，失敗時會留下截圖與可重播的操作記錄。執行 `npm run report` 可以開啟測試報告。

## 測試資料

[測試伺服器](hw3_fixture.py) 使用 HW3 本身的網頁、HTTP 路由與資料判斷程式，將外部航班、氣象和交通服務的資料換成固定回傳值。船班則由 HW3 原有的讀取程式載入 [測試班表](fixtures/2026-12.json)。日期固定為 2026 年 12 月 10 日，測試執行時無需設定 API 金鑰。

瀏覽器測試會阻擋地圖套件的外部請求，使用 HW3 的離線模式驗證側欄操作與地圖載入失敗提示。
