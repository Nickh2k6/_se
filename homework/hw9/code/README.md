# hw9 程式實作

照著《從 LLM API 到 AI Agent》第 0～11 章與附錄，把書中**所有程式**整理成可以直接執行的筆記本，並在本機驗證過。

## 檔案

| 檔案 | 內容 |
|------|------|
| `notebooks/ch00.ipynb` ～ `ch11.ipynb` | 每章一本：書中所有「程式 X-Y」依序排列，後面附上該章的練習題解答（附錄 D） |
| `notebooks/appendix-b.ipynb` | 附錄 B 的除錯小工具：自動重試 `call_with_retry()`、`show_messages()` |
| `notebooks/appendix-c.ipynb` | 附錄 C 最終版校園小助理 Agent（Colab 版） |
| `campus_agent.py` | 附錄 C 的本機版，沒有 API key 時自動用 mock |
| `build_notebooks.py` | 從書的 markdown 自動產生上面所有檔案（書改了就重跑一次） |
| `test_notebooks.py` | 在本機把所有筆記本執行一遍的測試 |
| `fake_gemini.py` | 測試用的假 Gemini 伺服器（不連網） |

每本筆記本裡，程式碼儲存格後面都附上書中的「預期輸出」，方便對照；書中只用來說明觀念、無法單獨執行的片段，以 markdown 顯示。

## 怎麼執行

### Google Colab（書中的方式）

1. 到 Colab 選「檔案 → 上傳筆記本」，上傳 `notebooks/` 裡想跑的那一章。
2. 左側 🔑 密鑰新增 `GEMINI_API_KEY`，打開「筆記本存取權」。
3. 從上到下依序執行。

沒有 API key 的話：第 5 章起把「準備環境」那格的 `USE_MOCK = False` 改成 `True`，就會用書中的 mock LLM 執行。第 2、3 章與第 4 章的程式 4-1～4-6 一定要真的 API。

### 本機

```bash
cd homework/hw9/code
pip install -r requirements.txt

# 最終版 Agent（不設定金鑰就是 mock）
export GEMINI_API_KEY=你的金鑰
python campus_agent.py

# 或用 Jupyter 開筆記本；第一格會自動從環境變數讀金鑰，取代 Colab 的密鑰功能
jupyter notebook notebooks/
```

## 測試

```bash
python test_notebooks.py           # 全部（約 1～2 分鐘）
python test_notebooks.py mock ch07 # 只跑某一種模式、某一章
```

| 模式 | 做法 | 驗證什麼 |
|------|------|---------|
| `mock` | 把 `USE_MOCK` 改成 `True` 執行；需要真的 API 的儲存格會略過 | 書中第 4～10 章的 mock 流程、工具、Agent 迴圈、記憶、RAG、練習題 |
| `fake` | `USE_MOCK` 維持 `False`，但把 Gemini SDK 與 `requests.post` 換成 `fake_gemini.py` | `call_llm()`、`call_llm_tools()`、`gemini_rest()` 這些真的 API 路徑：訊息格式轉換、`function_call` ／ `function_response`、token 用量 |

`fake_gemini.py` 回傳的是用真的 `google-genai` 型別組成的回應，而且會檢查「`function_call` 後面一定要接 `function_response`」、「模型要用的工具有出現在 `tools` 宣告裡」，所以格式寫錯會被抓出來。

目前結果：28 次筆記本執行（14 本 × 2 種模式）加上 `campus_agent.py`，全部通過。

**沒有驗證到的部分**：這個環境沒有 Gemini API key，所以沒有真的連上 Gemini；模型實際的回答內容、`gemini-3.5-flash-lite` 這個模型名稱是否可用，要在 Colab 上用自己的金鑰確認。第 11 章的 LangChain 範例（程式 11-1、練習 11-2、11-3）也只能用真的 API 執行。

## 和書中程式不同的地方

筆記本裡的程式都和書中一字不差，只有以下「補充」儲存格是另外加的，都有標示【筆記本補充】：

1. **每本的第一格**：在 Colab 上什麼都不做；在本機 Jupyter 上，讓 `from google.colab import userdata` 改從環境變數讀金鑰。
2. **第 5、6、7 章的 mock 提前定義**：書中先用真的 API 示範（程式 5-3、6-4、7-2），後面才寫 mock（程式 5-6、6-5、7-3）。`USE_MOCK = True` 從上到下執行時會遇到 `llm` 或 `llm_tools` 還沒定義，所以在第一次用到之前，先放一份內容相同的 mock 定義。
3. **練習 6-3、7-3**：解答用到第 5 章的 `TOOL_PROMPT`、`mock_llm()` 等，先把這些定義從第 5 章搬過來。
4. **練習 8-2**：書中的解答是「把 `run_agent()` 裡的某一行換成另一行」，筆記本裡直接放改好的完整函式。

另外發現書中有一處「沒有 API key 就跑不完」的地方，沒有修改：第 4 章的程式 4-7（mock）用到的 `SYSTEM_PROMPT`、`JSON_FORMAT_PROMPT` 定義在需要 API 的程式 4-1、4-2 裡，所以第 4 章沒有金鑰時只能看、不能完整執行。
