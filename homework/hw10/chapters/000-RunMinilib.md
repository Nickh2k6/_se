# 第 0 章　如何建置與執行 Minilib

先用 `lake build` 讓 Lean 檢查整個專案，再用 `#eval` 算一個費氏數。這樣就能練習讀 Minilib 時常做的兩件事，**檢查證明**和**計算結果**。如果想執行專案自帶的程式入口，可以用 `lake exe minilib`。

## 0.1 在哪個資料夾下指令

打開終端機，進到放著 `lakefile.toml` 的 Lean 專案資料夾。

```bash
cd /home/nickh/school/lean-minilib
pwd
lake env lean --version
```

`pwd` 會印出你目前所在的資料夾，這裡應顯示 `/home/nickh/school/lean-minilib`。下一行會顯示 Lean 版本。這份 Minilib 指定的是 **Lean 4.36.0**，版本寫在 `lean-toolchain`。**Lake** 是 Lean 的專案工具，會照 `lakefile.toml` 的設定找程式碼和需要建置的項目。接下來的終端機指令都在這個資料夾執行。[專案設定](../../lean-minilib/lakefile.toml) · [版本設定](../../lean-minilib/lean-toolchain)

## 0.2 檢查整個專案

```bash
lake build
```

`build` 是「建置」的意思。Lake 會按依賴順序處理程式，例如某個檔案匯入另一個模組，就先處理被匯入的模組。過程中，Lean 也會檢查檔案裡的定理證明。第一次建置要處理較多檔案，成功後會出現類似 `Build completed successfully` 的訊息。

這個專案預設會建置 `minilib` 執行程式與 `Examples` 範例。只想重新檢查範例時，可指定範例這個建置目標。

```bash
lake build Examples
```

可以從 `Examples/Logic.lean` 開始看。它用已經證好的邏輯定理寫出新的 `example`，Lean 建置時會一併檢查這些例子。[範例入口](../../lean-minilib/Examples.lean) · [邏輯範例](../../lean-minilib/Examples/Logic.lean)

## 0.3 動手算第 10 個費氏數

費氏數列從 0、1 開始，之後每一項是前兩項的和。我們用 Minilib 的 `fib` 算索引 10 的值。

在 `lean-minilib` 資料夾的最外層新建 `RunDemo.lean`，與 `lakefile.toml` 放在一起。把下面的內容貼進去並存檔。

```lean
import Minilib.Fibonacci

-- 查 fib 需要什麼輸入，以及會回傳什麼
#check Minilib.NumberTheory.fib

-- 從第 0 項開始編號，計算第 10 項
#eval Minilib.NumberTheory.fib 10

-- 請 Lean 檢查「第 10 項等於 55」的證明
example : Minilib.NumberTheory.fib 10 = 55 := by
  decide
```

回到終端機執行下面這行。

```bash
lake env lean RunDemo.lean
```

`lake env` 讓後面的 `lean` 在這個專案的環境裡執行，所以它找得到剛建置好的 Minilib 模組。畫面會顯示類似下面兩行。

```text
Minilib.NumberTheory.fib : Nat → Nat
55
```

- **`#check` 查型別。** `Nat → Nat` 表示 `fib` 吃一個自然數，也回傳一個自然數。
- **`#eval` 做計算。** 把 10 傳給 `fib`，終端機印出 55。可以把 10 改成 11，存檔後重跑，答案就會是 89。
- **`example` 檢查證明。** `decide` 在這裡能直接算出等式是否成立。證明通過時，這一段通常安靜地結束。若想看報錯的樣子，可以只把等式右邊的 `55` 暫時改成 `56`，重跑後再改回來。

後面也會看到標記為 `noncomputable` 的定義。這類定義仍可拿來陳述定理和檢查證明，想查看它的型別時，可用 `#check`。例如 Minilib 的實數是以數學公理提供的，和上面這個能直接計算的自然數函式不同。[費氏數列原始檔](../../lean-minilib/Minilib/Fibonacci.lean) · [第 9 章 費氏數列](./009-Fibonacci.md)

## 0.4 開啟一個檔案，查看證明走到哪裡

在終端機，可以直接檢查現成的 Lean 檔案。

```bash
lake env lean Minilib/Fibonacci.lean
```

這會檢查檔案裡的定義和證明。如果檔案沒有 `#eval` 或其他輸出指令，畫面可能只顯示警告，也可能沒有輸出。若出現錯誤，訊息會帶檔名和行號，可以從第一個錯誤位置往回看。

如果你已經在 VS Code 使用 Lean 4 擴充功能，可以開啟整個 `lean-minilib` 資料夾，再打開 `Minilib/Fibonacci.lean`。把游標移到 `fib_coprime` 定理的 `induction n with` 或後面的某行證明，**Lean Infoview** 這個資訊面板會顯示當時有哪些已知條件，以及 `⊢` 右邊還要證什麼。這就是下一章會用到的「證明狀態」。[第 1 章 Lean 語法](./001-LeanSyntax.md)

## 0.5 執行專案的程式入口

```bash
lake exe minilib
```

`exe` 是執行專案所設定的程式。這個專案的入口是 `Main.lean` 裡的 `main`，它會印出一行以 `minilib v1.165:` 開頭的文字，後面接上一串模組名稱。若你想自行改輸入並計算一個數值，用 0.3 節的 `#eval` 就能看到結果。[程式入口](../../lean-minilib/Main.lean)

## 0.6 常見狀況

| 看到的情況 | 可以先檢查什麼 |
|---|---|
| Lake 說找不到設定檔 | 用 `pwd` 確認你在 `lean-minilib` 裡，再確認同一層有 `lakefile.toml` |
| Lean 找不到 `Minilib` 或提到缺少 `.olean` | 先確認 `lake build` 有完成，再用 `lake env lean RunDemo.lean`。`.olean` 是 Lean 建置後供其他檔案匯入的模組檔 |
| 找不到 `RunDemo.lean` | 確認檔案已存到 `lean-minilib` 最外層，大小寫和指令一致 |
| `unknown identifier` | 檢查上方是否有對應的 `import`，再對照完整名稱 `Minilib.NumberTheory.fib` |
| `lake: command not found` | 終端機找不到 Lake。若已安裝 Lean，先開一個新的終端機，執行 `command -v lake` 確認是否找得到 |

[開始第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
