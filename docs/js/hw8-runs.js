// hw8 的假終端機：前四個指令現場從 npm 載入 kinmen-aqi@0.1.0，在瀏覽器裡呼叫看板的 API
// 讀不到時改用 2026-12-11 凌晨在我電腦上用 node src/cli.js 跑出的輸出
const PKG = 'https://cdn.jsdelivr.net/npm/kinmen-aqi@0.1.0/src/';
const LIVE_NOTE = '剛從 npm 載入 kinmen-aqi@0.1.0，在你的瀏覽器裡查的，和在終端機跑的輸出相同。';
const FALLBACK_NOTE = '現在讀不到看板或 npm，這是 12 月 11 日凌晨在我電腦上跑的結果。';

// 只載入一次；瀏覽器的 fetch 要由 window 呼叫，所以用套件的 fetch 選項包一層傳進去
let loaded;
const loadPackage = () => {
  loaded ??= Promise.all([import(`${PKG}index.js`), import(`${PKG}format.js`)]).then(([lib, format]) => ({
    client: new lib.KinmenAqi({ fetch: (...args) => fetch(...args), timeoutMs: 8000 }),
    format,
  }));
  loaded.catch(() => { loaded = undefined; });
  return loaded;
};

export const RUNS = [
  {
    id: 'now', label: '現在', cmd: 'kinmen-aqi',
    load: async () => {
      const { client, format } = await loadPackage();
      const { formatNow } = format;
      return (formatNow(await client.now())).split('\n');
    },
    liveNote: LIVE_NOTE, fallbackNote: FALLBACK_NOTE, note: FALLBACK_NOTE,
    lines: ["金門　2026-12-11 01:00", "AQI 32　良好", "主要污染物：—", "PM2.5 9　PM10 13　臭氧 22　二氧化氮 7", "風速 3.1 m/s　風向 37°", "今天到目前：最高 32、平均 31.5（2 小時）"],
  },
  {
    id: 'tomorrow', label: '明天', cmd: 'kinmen-aqi tomorrow',
    load: async () => {
      const { client, format } = await loadPackage();
      const { formatTomorrow } = format;
      return (formatTomorrow(await client.tomorrow())).split('\n');
    },
    liveNote: LIVE_NOTE, fallbackNote: FALLBACK_NOTE, note: FALLBACK_NOTE,
    lines: ["金門　明天 2026-12-12", "環境部預報：AQI 50　良好（2026-12-10 22:00 發布）", "模型預測：還沒上傳"],
  },
  {
    id: 'hourly', label: '每小時', cmd: 'kinmen-aqi hourly --hours 6',
    load: async () => {
      const { client, format } = await loadPackage();
      const { formatHourly } = format;
      return (formatHourly(await client.hourly({ hours: 6 }))).split('\n');
    },
    liveNote: LIVE_NOTE, fallbackNote: FALLBACK_NOTE, note: FALLBACK_NOTE,
    lines: ["2026-12-10 20:00   27  良好", "2026-12-10 21:00   26  良好", "2026-12-10 22:00   27  良好", "2026-12-10 23:00   28  良好", "2026-12-11 00:00   31  良好", "2026-12-11 01:00   32  良好"],
  },
  {
    id: 'accuracy', label: '準不準', cmd: 'kinmen-aqi accuracy --days 30',
    load: async () => {
      const { client, format } = await loadPackage();
      const { formatAccuracy } = format;
      return (formatAccuracy(await client.daily({ days: 30 }))).split('\n');
    },
    liveNote: LIVE_NOTE, fallbackNote: FALLBACK_NOTE, note: FALLBACK_NOTE,
    lines: ["金門　2026-11-12 ～ 2026-12-11　實測值：官方日 AQI", "環境部預報：14 天　MAE 20.7　RMSE 23.7　等級猜對 64.3%", "明天＝今天（基準線）：14 天　MAE 24.6　RMSE 29.2　等級猜對 42.9%", "我的模型：14 天　MAE 19.7　RMSE 24.2　等級猜對 64.3%", "模型＋預報：14 天　MAE 18.6　RMSE 20.9　等級猜對 64.3%"],
  },
  {
    id: 'range', label: '參數超出範圍', cmd: 'kinmen-aqi hourly --hours 2000', kind: 'error',
    note: '超出 1 到 1440 的範圍時，請求根本不會送出，錯誤訊息印到 stderr，結束碼是 1。',
    lines: ["hours 要是 1～1440 的整數：2000"],
  },
  {
    id: 'test', label: '跑測試', cmd: 'node --test --test-reporter=spec test/*.test.js',
    note: '23 個測試全過。測試用假的 fetch，不會真的連到看板。',
    lines: ["✔ AQI 等級邊界與小數 (1.228319ms)", "✔ 日期加減跨年 (0.304404ms)", "✔ now 把觀測、等級和今天統計合在一起 (14.312463ms)", "✔ 看板沒有觀測時 now 回傳 null (0.36963ms)", "✔ tomorrow 只取明天的預報和預測 (0.466922ms)", "✔ 明天的預報還沒發布時 forecast 是 null (0.309435ms)", "✔ 看板沒給 forecasts、predictions 時 tomorrow 不會壞掉 (0.321527ms)", "✔ 看板沒給 today 時 tomorrow 丟出看得懂的錯誤 (0.576666ms)", "✔ hourly 帶上 hours 並回傳 rows (0.519778ms)", "✔ daily 的參數對應到 API 的查詢字串 (0.552184ms)", "✔ 超出範圍的參數不送出請求 (0.251914ms)", "✔ API 的錯誤訊息和狀態碼會帶出來 (0.820828ms)", "✔ 回傳不是 JSON 時丟出錯誤 (0.380501ms)", "✔ 連不上時包成 KinmenAqiError 並保留原因 (0.22628ms)", "✔ 上傳預測：單筆包成陣列並帶 token (0.306669ms)", "✔ 讀取的請求不帶 token (0.201306ms)", "✔ 沒有 token 或筆數不對時不送出上傳 (0.161768ms)", "✔ now：有資料與沒有資料 (0.713504ms)", "✔ tomorrow：預報和預測都還沒有 (0.137204ms)", "✔ tomorrow：預報和預測並列 (0.807842ms)", "✔ hourly：缺值的小時照樣列出 (0.548678ms)", "✔ accuracy：沒有可比較天數的來源另外說明 (0.218323ms)", "✔ status：最近一次抓取失敗時顯示訊息 (0.150087ms)", "ℹ tests 23", "ℹ suites 0", "ℹ pass 23", "ℹ fail 0", "ℹ cancelled 0", "ℹ skipped 0", "ℹ todo 0", "ℹ duration_ms 68.348613"],
  },
];
