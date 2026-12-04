# 第 68 章　ExpIneq：指數與對數的基本不等式

> 原始檔：`Minilib/ExpIneq.lean`（約 46 行）　依賴：`Log`（第 61 章）、`TrigIneq`（第 67 章）　新增公理：無

## 本章重點

這一章很短，但證明了分析中最常用的不等式之一：**對所有實數 `x`，`1 + x ≤ eˣ`**（`add_one_le_exp`）。從它立刻推出兩個對數不等式：`log y ≤ y − 1`（`log_le_sub_one`）與 `1 − 1/y ≤ log y`（`one_sub_inv_le_log`），兩者都只要 `y > 0`。這三個不等式是下一章算幾不等式（AM–GM，第 69 章）的核心工具，也被 Young 不等式（第 199 章）、Euler 常數（第 186 章）、對數估計（第 187 章）等章節使用。

## 數學背景

`1 + x ≤ eˣ` 的幾何意義：曲線 `y = eˣ` 是**凸函數**（往上彎），而 `y = 1 + x` 正好是它在 `x = 0` 處的切線。凸函數永遠在自己的切線上方，所以不等式成立，而且只有在 `x = 0` 時取等號。

本章的證明分兩半：

- **`x ≥ 0`**：第 18 章（`Series`）已經證過 `one_add_le_exp`。那裡的想法是 `eˣ = 1 + x + x²/2! + …`，`x ≥ 0` 時每一項都非負，所以整個和至少有前兩項 `1 + x` 那麼大。
- **`x < 0`**：此時級數有正有負，不能這樣做。改用「導數非負 ⇒ 遞增」。令 `g(t) = e^{−t} − 1 + t`，則 `g(0) = 0`，`g'(t) = −e^{−t} + 1`。當 `t ≥ 0` 時 `e^{−t} ≤ e⁰ = 1`，所以 `g'(t) ≥ 0`，`g` 在 `[0, ∞)` 遞增。取 `t = −x > 0`，得 `g(−x) = eˣ − 1 − x ≥ g(0) = 0`。

**對數不等式**：`log`（自然對數）是 `exp` 的反函數（第 61 章），也就是 `exp (log y) = y`（`y > 0`）。
- 在 `1 + x ≤ eˣ` 中代入 `x = log y`：`1 + log y ≤ y`，即 `log y ≤ y − 1`。
- 再把這個結果用在 `1/y` 上：`log(1/y) ≤ 1/y − 1`；因為 `log(1/y) = −log y`，移項得 `1 − 1/y ≤ log y`。

所以對 `y > 0`，`log y` 被夾在 `1 − 1/y` 和 `y − 1` 之間。例如 `y = 2`：`0.5 ≤ log 2 ≈ 0.693 ≤ 1`。

## 定義與符號

本章沒有新定義。沿用：

- `exp`：用冪級數 `Σ xⁿ/n!` 定義的指數函數（定義在第 18 章 `Series`，微分性質在第 60 章 `Exp`）。
- `log`（第 61 章 `Log`）：`log y` 定義為「`y > 0` 時，用 `Classical.choose` 選出滿足 `exp x = y` 的那個 `x`；否則為 0」。
- `inv y`：`y` 的倒數 `1/y`（體的運算，`inv_pos` 在第 4 章 `Order`）。
- `Trig.ge_of_deriv_nonneg`（第 67 章）：若 `g` 處處可微、導數在 `t ≥ 0` 時非負，則 `x ≥ 0` 時 `g 0 ≤ g x`。

## 招牌定理精講

### 定理：`Minilib.Log.add_one_le_exp`

- **Lean 敘述**：

```lean
theorem add_one_le_exp (x : Real) : 1 + x ≤ exp x := by
```

- **白話翻譯**：對任意實數 `x`，`1 + x ≤ eˣ`。

- **證明思路**：分 `x ≥ 0`（引用第 18 章的 `one_add_le_exp`）與 `x ≤ 0`（對 `g(t) = e^{−t} − 1 + t` 用「導數非負 ⇒ 遞增」，在 `t = −x` 處比較）。

- **Lean 證明逐段解說**：

```lean
  rcases le_total 0 x with h | h
  · exact one_add_le_exp h
```

`le_total 0 x` 給出 `0 ≤ x ∨ x ≤ 0`。第一種情況直接用已有定理。

```lean
  · have := Trig.ge_of_deriv_nonneg (g := fun t => exp (-1 * t) - 1 + t) (g' := fun t => -1 * exp (-1 * t) + 1)
      (fun t => deriv_eq_of (deriv_add (deriv_sub (deriv_exp_mul (-1) t) (deriv_const 1 t)) (deriv_id t))
        (by grind))
```

第二種情況，呼叫第 67 章的 `ge_of_deriv_nonneg`，並用具名參數指定 `g(t) = exp(−1·t) − 1 + t`、`g'(t) = −1·exp(−1·t) + 1`。（寫成 `-1 * t` 而不是 `-t`，是為了配合 `deriv_exp_mul k x`：「`exp(k·x)` 的導數是 `k·exp(k·x)`」。）導數用 `deriv_add`、`deriv_sub` 把三塊拼起來：`exp(−t)` 的導數、常數 1 的導數 0、`t` 的導數 1。拼出來的式子是 `-1 * exp(-1*t) - 0 + 1`，和我們寫的 `g'` 差一個 `- 0`，所以用 `deriv_eq_of … (by grind)` 換成想要的形式。

```lean
      (fun t ht => by
        have := exp_le_exp (x := -1 * t) (y := 0) (by grind); rw [exp_zero] at this; grind)
```

導數非負的證明：`t ≥ 0` 時 `−t ≤ 0`，`exp` 遞增（`exp_le_exp`）所以 `exp(−t) ≤ exp 0 = 1`，於是 `−exp(−t) + 1 ≥ 0`。

```lean
      (x := -x) (by grind)
    have e : -1 * -x = x := by grind
    simp only [e, mul_zero, exp_zero] at this; grind
```

指定比較點是 `−x`，並證明 `0 ≤ −x`（由 `x ≤ 0`）。這時得到 `this : exp(−1·0) − 1 + 0 ≤ exp(−1·(−x)) − 1 + (−x)`。用 `e`（`−1·(−x) = x`）、`mul_zero`（`−1·0 = 0`）、`exp_zero`（`exp 0 = 1`）化簡成 `1 − 1 + 0 ≤ exp x − 1 − x`，最後 `grind` 移項得到 `1 + x ≤ exp x`。

### 定理：`Minilib.Log.log_le_sub_one`

- **Lean 敘述**：

```lean
theorem log_le_sub_one {y : Real} (hy : 0 < y) : log y ≤ y - 1 := by
```

- **白話翻譯**：對正實數 `y`，`log y ≤ y − 1`。

- **證明思路**：把 `x = log y` 代入 `1 + x ≤ eˣ`，再用 `e^{log y} = y`。

- **Lean 證明逐段解說**：

```lean
  have := add_one_le_exp (log y); rw [exp_log hy] at this; grind
```

一行解決：先得到 `1 + log y ≤ exp (log y)`，再用 `exp_log hy`（`y > 0` ⇒ `exp (log y) = y`）改寫成 `1 + log y ≤ y`，`grind` 移項。

### 定理：`Minilib.Log.one_sub_inv_le_log`

- **Lean 敘述**：

```lean
theorem one_sub_inv_le_log {y : Real} (hy : 0 < y) : 1 - inv y ≤ log y := by
```

- **白話翻譯**：對正實數 `y`，`1 − 1/y ≤ log y`。

- **Lean 證明逐段解說**：

```lean
  have := log_le_sub_one (inv_pos hy); rw [log_inv hy] at this; grind
```

`inv_pos hy` 證明 `1/y > 0`，所以可以把 `log_le_sub_one` 用在 `1/y`：`log(1/y) ≤ 1/y − 1`。`log_inv`（第 61 章）說 `log(1/y) = −log y`，改寫後得 `−log y ≤ 1/y − 1`，`grind` 移項成 `1 − 1/y ≤ log y`。

## 其他定理一覽

本章只有上面三個定理，已全部精講。

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `add_one_le_exp` | `1 + x ≤ eˣ`（所有實數） | 分正負；負的部分用 `ge_of_deriv_nonneg` |
| `log_le_sub_one` | `log y ≤ y − 1`（`y > 0`） | 代入 `x = log y` |
| `one_sub_inv_le_log` | `1 − 1/y ≤ log y`（`y > 0`） | 對 `1/y` 用上一條 |

## 本章值得注意的 Lean 寫法

- **具名參數覆寫比較點 `(x := -x)`**：`ge_of_deriv_nonneg` 的 `x` 是隱含參數 `{x : Real}`，這裡用 `(x := -x)` 明確指定成 `-x`。注意等號左邊的 `x` 是定理參數名，右邊的 `x` 是我們手上的變數，兩者恰好同名。
- **`-1 * t` 而不是 `-t`**：為了讓函式的形狀和既有引理 `deriv_exp_mul` 完全對上。Lean 的改寫與套用是「看形狀」的，`-t` 和 `-1 * t` 在數學上相等，但語法上不同，引理不會自動配對。
- **`simp only [e, mul_zero, exp_zero] at this`**：一次用多個等式化簡假設；`e` 是當場證明的區域等式，也可以放進 `simp` 清單。
- **一行證明鏈 `have := …; rw […] at this; grind`**：先產生一個事實、改寫成合適形式、再交給自動化收尾，是本庫非常典型的寫法。

## 小結

本章把 `1 + x ≤ eˣ` 從 `x ≥ 0` 推廣到所有實數，並導出 `1 − 1/y ≤ log y ≤ y − 1`。`import Minilib.ExpIneq` 的模組有第 69 章（`AMGM`）、第 183 章（`WeightedAMGM`）、第 186 章（`EulerGamma`）、第 187 章（`LogBounds`）、第 199 章（`Young`）。下一章會看到 `1 + x ≤ eˣ` 如何以非常漂亮的方式推出算幾不等式。
