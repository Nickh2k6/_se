# 第 71 章　ExpPowBound：複利永遠不超過連續複利

> 原始檔：`Minilib/ExpPowBound.lean`（約 50 行）　依賴：`ExpGrowth`（第 70 章）　新增公理：無

## 本章重點

這一章證明 **`(1 + x/n)ⁿ ≤ eˣ`**（招牌定理 `compound_le_exp`，條件是 `n ≥ 1` 且 `1 + x/n ≥ 0`）。用金融的話說：把一年利率 `x` 拆成 `n` 期複利，不管拆多細，得到的本利和都不會超過「連續複利」`eˣ`。證明的核心是更一般的 `one_add_npow_le_exp`：`1 + y ≥ 0` ⇒ `(1 + y)ⁿ ≤ e^{n y}`，它是第 68 章 `1 + y ≤ eʸ` 兩邊取 `n` 次方的結果。本章還順便提供兩個好用的小工具：`npow_le_npow`（`0 ≤ a ≤ b` ⇒ `aⁿ ≤ bⁿ`）與 `npow_exp`（`(eʸ)ⁿ = e^{n y}`）。這些結果之後用在 `e` 的極限定義（第 184 章）、`n!` 的上界（第 196 章）、`(1 + x/n)ⁿ → eˣ`（第 197 章）等。

## 數學背景

**複利**：本金 1 元、年利率 `x`。
- 一年結算一次：年底 `1 + x`。
- 分成 `n` 期，每期利率 `x/n`：年底 `(1 + x/n)ⁿ`。
- `n → ∞`（連續複利）：極限是 `eˣ`。

例如 `x = 1`：`n = 1` 得 2、`n = 2` 得 2.25、`n = 12` 約 2.613、`n = 365` 約 2.7146，都小於 `e ≈ 2.71828`。本章證明的正是「每一個都 ≤ `eˣ`」這個上界（極限的部分在第 197 章）。

**證明想法**只有兩行：

1. 第 68 章：對任意實數 `y`，`1 + y ≤ eʸ`。
2. 若 `1 + y ≥ 0`，兩邊都非負，可以取 `n` 次方保持不等號：`(1 + y)ⁿ ≤ (eʸ)ⁿ = e^{n y}`。

代入 `y = x/n`，`e^{n · x/n} = eˣ`，就得到 `(1 + x/n)ⁿ ≤ eˣ`。

注意條件 `1 + y ≥ 0` 不能省略：例如 `y = −3`、`n = 2`，`(1 − 3)² = 4`，但 `e^{−6}` 很小。取偶次方會把負數變正，所以需要底數非負。

## 定義與符號

本章沒有新定義。沿用：

- `npow a n`（第 3 章 `Algebra`）：`aⁿ`，遞迴定義 `npow a 0 = One.one`（即 1）、`npow a (n+1) = npow a n * a`。
- `exp`、`exp_add`（`e^{x+y} = eˣ eʸ`）、`exp_zero`（第 18、60 章）。
- `add_one_le_exp`（第 68 章）：`1 + x ≤ exp x`。
- `natCast n`：自然數 `n` 轉成實數；`inv`：倒數。

## 招牌定理精講

### 定理：`Minilib.Log.one_add_npow_le_exp`

- **Lean 敘述**：

```lean
theorem one_add_npow_le_exp {y : Real} (hy : 0 ≤ 1 + y) (n : Nat) : npow (1 + y) n ≤ exp (natCast n * y) := by
```

- **白話翻譯**：`y` 是實數，前提 `hy` 說 `1 + y ≥ 0`；`n` 是自然數。結論：`(1 + y)ⁿ ≤ e^{n·y}`。

- **證明思路**：把右邊 `e^{n y}` 寫成 `(eʸ)ⁿ`，然後由 `0 ≤ 1 + y ≤ eʸ` 和「非負數的冪保持大小順序」得證。

- **Lean 證明逐段解說**：

```lean
  rw [← npow_exp]; exact npow_le_npow hy (add_one_le_exp y) n
```

- `rw [← npow_exp]`：`npow_exp y n : npow (exp y) n = exp (natCast n * y)`。加上 `←` 表示「由右往左改寫」，把目標中的 `exp (natCast n * y)` 換成 `npow (exp y) n`。目標變成 `(1 + y)ⁿ ≤ (eʸ)ⁿ`。
- `npow_le_npow hy (add_one_le_exp y) n`：需要 `0 ≤ 1 + y`（就是 `hy`）和 `1 + y ≤ exp y`（第 68 章），直接得到 `(1 + y)ⁿ ≤ (eʸ)ⁿ`。

### 定理：`Minilib.Log.compound_le_exp`

- **Lean 敘述**：

```lean
theorem compound_le_exp {x : Real} {n : Nat} (hn : 0 < n) (h : 0 ≤ 1 + x * inv (natCast n)) :
    npow (1 + x * inv (natCast n)) n ≤ exp x := by
```

- **白話翻譯**：`x` 是實數，`n` 是正整數（`hn`），且 `1 + x/n ≥ 0`（`h`）。結論：`(1 + x/n)ⁿ ≤ eˣ`。（程式碼中 `x/n` 寫成 `x * inv (natCast n)`。）

- **證明思路**：套用 `one_add_npow_le_exp`，`y = x/n`，再化簡 `n · (x/n) = x`。

- **Lean 證明逐段解說**：

```lean
  have e : natCast n * (x * inv (natCast n)) = x := by
    have := mul_inv_cancel (natCast n) (fun e => (natCast_pos n hn).2 e.symm)
    rw [CommRing.mul_comm x, ← mul_assoc, this, one_mul]
```

先證 `n · (x · (1/n)) = x`。`mul_inv_cancel` 需要 `n ≠ 0`，由 `natCast_pos n hn : 0 < (n : Real)` 的第二部分（`0 ≠ n`）取得。然後一連串改寫：交換 `x · (1/n)` 為 `(1/n) · x`，結合律變成 `(n · (1/n)) · x`，用 `n · (1/n) = 1`，最後 `1 · x = x`。

```lean
  have := one_add_npow_le_exp h n; rwa [e] at this
```

套用前一個定理得到 `(1 + x/n)ⁿ ≤ exp (n · (x/n))`，再用 `e` 改寫成 `exp x`。`rwa` 是「`rw` 之後再 `assumption`」：改寫完 `this` 正好就是目標，自動收尾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `npow_le_npow` | `0 ≤ a ≤ b` ⇒ 對所有 `n`，`aⁿ ≤ bⁿ` | 以「模式匹配」寫的遞迴證明（`| 0 => …`、`| n + 1 => …`）；歸納步驟把 `aⁿ ≤ bⁿ` 與 `a ≤ b` 兩個不等式相乘 |
| `npow_exp` | `(eʸ)ⁿ = e^{n·y}` | 同樣是遞迴證明；歸納步驟 `(eʸ)ⁿ · eʸ = e^{ny} · eʸ = e^{ny + y}`，用 `← exp_add` 合併再 `congr 1; grind` 比較指數 |

`npow_le_npow` 的歸納步驟值得細看：

```lean
  | n + 1 => by
    have ih := npow_le_npow ha hab n
    have h1 := mul_le_mul_right ih ha
    have h2 := mul_le_mul_right hab (npow_nonneg (le_trans _ _ _ ha hab) n)
    show npow a n * a ≤ npow b n * b; grind
```

`ih` 是對 `n` 的結果（直接遞迴呼叫自己），`h1 : aⁿ · a ≤ bⁿ · a`，`h2 : a · bⁿ ≤ b · bⁿ`（需要 `bⁿ ≥ 0`，因為 `b ≥ a ≥ 0`）。兩條串起來就是 `aⁿ⁺¹ ≤ bⁿ⁺¹`。

## 本章值得注意的 Lean 寫法

- **用模式匹配寫歸納證明**：`theorem … : ∀ n : Nat, P n | 0 => … | n + 1 => …`。這和 `induction n with` 效果相同，但歸納假設是透過**遞迴呼叫定理自己**（`npow_le_npow ha hab n`）得到的。Lean 會自動檢查遞迴呼叫的參數變小（`n < n + 1`），保證不會無窮循環。
- **`rw [← h]`**：反向改寫，把等式右邊換成左邊。
- **`rwa [e] at this`**：`rw` + `assumption`。
- **`congr 1`**：要證 `exp A = exp B` 時，`congr 1` 把目標「剝掉一層函式」，變成 `A = B`。
- **`show One.one = exp (0 * y); …; rfl`**（`npow_exp` 的基底）：`npow` 的 0 次方是 `One.one`，最後用 `rfl` 確認 `One.one` 和 `1` 在定義上相同。

## 小結

本章把 `1 + y ≤ eʸ` 提升為 `(1 + y)ⁿ ≤ e^{ny}`，得到「複利上界」`(1 + x/n)ⁿ ≤ eˣ`。`import Minilib.ExpPowBound` 的模組有第 73 章（`TermwiseSeries`）、第 184 章（`ELimit`，用 `compound_le_exp` 夾出 `(1 + 1/n)ⁿ → e`）、第 191 章（`BinomLog`）、第 196 章（`FactUpper`）、第 198 章（`Rpow`）；第 197 章（`ExpLimit`）也用到 `npow_le_npow` 與 `one_add_npow_le_exp`。
