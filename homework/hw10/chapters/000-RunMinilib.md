# 第 0 章　在 VS Code 建置 Minilib、檢查證明

裝好 VS Code 的 **Lean 4** 擴充功能後，先開啟 `lean-minilib` 專案資料夾，再用 `lake build` 建置。接著打開 `.lean` 檔，讓 Lean 在你編輯時檢查程式，並用 **Lean Infoview**（顯示證明目標和訊息的面板）讀結果。這章會用費氏數範例，帶你看懂證明通過、算出錯誤的等式、目標沒解完，以及用 `sorry` 暫時跳過目標時的訊息。

## 0.1 在 VS Code 開啟 Minilib

1. 已經有 `lean-minilib` 資料夾的話，直接進到下一步。如果還沒有，可以在終端機執行 `git clone https://github.com/ccc-lean/lean-minilib.git`，把 GitHub 上的專案複製到電腦。
2. 在 VS Code 選「檔案 → 開啟資料夾」（File → Open Folder），選取 `lean-minilib`。左側檔案總管的最外層應該看得到 `lakefile.toml`、`lean-toolchain` 和 `Minilib/`。`homework/hw10` 放的是這本書的 Markdown，Lean 原始碼在 `lean-minilib`。
3. 選「終端機 → 新增終端機」（Terminal → New Terminal），在 VS Code 下方的終端機執行以下指令，確認資料夾和版本。

```bash
pwd
lake env lean --version
```

`pwd` 會印出終端機目前所在的資料夾。接下來的指令都在 `lean-minilib` 最外層執行。**Lake** 是 Lean 的專案工具，會依照 `lakefile.toml` 找到要建置的項目。`lake env lean --version` 會顯示專案使用的 Lean 版本。本書對照的版本是 **Lean 4.36.0**，你手上的專案則以 `lean-toolchain` 裡寫的版本為準。擴充功能負責在 VS Code 顯示結果，實際檢查程式的是 Lean 工具鏈，也就是 Lean、Lake 等命令列工具。 [專案設定](https://github.com/ccc-lean/lean-minilib/blob/main/lakefile.toml) · [版本設定](https://github.com/ccc-lean/lean-minilib/blob/main/lean-toolchain) · [Lean 官方設定指南](https://lean-lang.org/install/manual/)

## 0.2 在 VS Code 終端機建置專案

```bash
lake build
```

「建置」就是讓 Lake 按順序處理專案檔案。例如某個檔案需要匯入另一個檔案，Lake 就先處理被匯入的檔案。過程中 Lean 也會檢查定理的證明。第一次建置要處理較多檔案。看到 `Build completed successfully` 代表這次的建置項目已成功處理，也可以回頭看輸出裡有沒有 `warning`（警告）。

這個專案預設會建置 `minilib` 執行程式與 `Examples` 範例。只想重新檢查範例時，可指定範例這個建置目標。

```bash
lake build Examples
```

可以從 `Examples/Logic.lean` 開始看。它用已經證好的邏輯定理寫出新的 `example`，Lean 建置時會一併檢查這些例子。 [範例入口](https://github.com/ccc-lean/lean-minilib/blob/main/Examples.lean) · [邏輯範例](https://github.com/ccc-lean/lean-minilib/blob/main/Examples/Logic.lean)

## 0.3 用 Lean Infoview 看計算與證明

費氏數列從 0、1 開始，之後每一項是前兩項的和。在 VS Code 的檔案總管裡新建 `RunDemo.lean`，和 `lakefile.toml` 放在同一層。把下面的內容貼進去並存檔。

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

保持 `RunDemo.lean` 開啟。如果右側沒看到 Lean Infoview，按 `Ctrl+Shift+Enter`（macOS 用 `Cmd+Shift+Enter`）開啟。等 Lean 檢查完，把游標移到下面的位置。 [Lean 4 擴充功能手冊](https://github.com/leanprover/vscode-lean4/blob/master/vscode-lean4/manual/manual.md#infoview)

| 游標位置 | 怎麼讀 |
|---|---|
| `#check` 那一行 | `Minilib.NumberTheory.fib : Nat → Nat` 是函式的型別，表示 `fib` 接收一個自然數，也回傳一個自然數。 |
| `#eval` 那一行 | `55` 是 `fib 10` 算出的值。把 `#eval` 那行的 `10` 改成 `11`，就會看到 `89`。 |
| `decide` 的開頭 | `⊢ Minilib.NumberTheory.fib 10 = 55` 是目前要證明的目標。`decide` 在這裡會直接判定這個等式是否成立。 |
| `decide` 的行尾 | 如果證明完成，這裡就沒有剩下的目標。再到 Infoview 的 `All Messages` 查看整個檔案的錯誤和警告。 |

## 0.4 怎麼判斷證明有沒有通過

先確認 Lean 檢查完了，再把游標放到證明最後一步的行尾。**目標全數解完，對應的宣告也沒有錯誤或 `sorry` 警告**，就可以判定這個範例的證明已通過 Lean 檢查。用 `RunDemo.lean` 最後兩行試試下面幾種情況。 [Lean 官方證明狀態說明](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Reading-Proof-States/) · [Lean 官方證明指令手冊](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)

| 怎麼改 | 看到什麼 | 代表什麼 |
|---|---|---|
| 保留 `= 55` 和 `decide` | 證明走到最後時，Infoview 會顯示 `No goals`，這段也沒有錯誤或警告。 | Lean 已接受這個等式的證明。 |
| 只把等式右邊的 `55` 改成 `56` | `decide` 那行出錯。移到那行會看到 Lean 判定這個等式不成立。`#eval` 仍然會顯示 `55`。 | `#eval` 顯示的是計算結果，證明要看 `example` 那段的檢查結果。 |
| 把 `56` 改回 `55`，再把 `decide` 換成 `skip` | `unsolved goals`，下方列出 `⊢ Minilib.NumberTheory.fib 10 = 55`。 | `skip` 讓目前的目標原封不動，證明走到最後時還有目標待解。 |
| 把 `skip` 換成 `sorry` | 即使沒有剩餘目標，也會出現 `declaration uses` 後面接著 `sorry` 的警告。 | `sorry` 是替還沒寫完的證明留的佔位符，這個目標被暫時跳過了。 |

練完後把最後一行改回 `decide`。讀書裡的例子時，可以開啟 `Minilib/Fibonacci.lean`，把游標移到 `fib_coprime` 的 `induction n with` 和下一行，觀察證明分成哪些情況。從 `⊢` 右邊讀目前要證的目標，再往上看 Lean 已經知道哪些條件。 [費氏數列原始檔](https://github.com/ccc-lean/lean-minilib/blob/main/Minilib/Fibonacci.lean) · [第 9 章 費氏數列](./009-Fibonacci.md)

## 0.5 用終端機重查單一檔案或執行程式

存檔後，也可以在 VS Code 的終端機檢查 `RunDemo.lean`。

```bash
lake env lean RunDemo.lean
```

`lake env` 讓 `lean` 找得到已經建置好的 Minilib 模組。成功時會印出 `#check` 和 `#eval` 的結果，通過的 `example` 通常沒有額外訊息。

```text
Minilib.NumberTheory.fib : Nat → Nat
55
```

想重查專案內的原始檔，把指令最後的檔名換掉就可以。

```bash
lake env lean Minilib/Fibonacci.lean
```

如果有錯，終端機會標出檔名和行號，可以先從第一個錯誤查起。要執行 Minilib 自帶的程式，則用 `lake exe`。

```bash
lake exe minilib
```

這會執行 `Main.lean` 裡的 `main`。本書對照的版本會印出一行以 `minilib v1.165:` 開頭的文字，後面接一串模組名稱。要自己代入數值就用 `#eval`。遇到標記為 `noncomputable`（無法直接產生可執行程式碼）的定義，仍可用 `#check` 查型別，也能用它來寫定理和證明。 [程式入口](https://github.com/ccc-lean/lean-minilib/blob/main/Main.lean)

## 0.6 常見狀況

| 看到的情況 | 可以先檢查什麼 |
|---|---|
| Lake 說找不到設定檔 | 用 `pwd` 確認終端機在 `lean-minilib` 裡，同一層應該有 `lakefile.toml`。 |
| `lake: command not found` | 重新開啟 VS Code 和終端機後再試。如果還是一樣，點編輯器右上角的 `∀`，選 `Documentation…` → `Show Setup Guide`，檢查 Lean 工具鏈是否已設定好。 [官方設定指南入口](https://github.com/leanprover/vscode-lean4#installing-lean-4) |
| Lean 找不到 `Minilib` 或提到缺少 `.olean` | `.olean` 是建置後供其他檔案匯入的模組檔。先確認 `lake build` 已完成，再用 `lake env lean RunDemo.lean` 確認。 |
| 找不到 `RunDemo.lean` | 確認檔案已存到 `lean-minilib` 最外層，大小寫和指令一致。 |
| `unknown identifier` | 檢查上方是否有 `import Minilib.Fibonacci`，再對照完整名稱 `Minilib.NumberTheory.fib`。 |

[開始第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
