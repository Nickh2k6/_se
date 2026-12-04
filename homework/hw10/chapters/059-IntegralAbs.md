# 第 59 章　IntegralAbs：積分的三角不等式

> 原始檔：`Minilib/IntegralAbs.lean`（約 37 行）　依賴：`IntegralCS`（第 58 章）　新增公理：無

## 本章重點

這是一個很短的章節，證明**積分的三角不等式**：若 `f` 在 `[a, b]` 上連續且 `a ≤ b`，則

```
|∫ₐᵇ f| ≤ ∫ₐᵇ |f|
```

意思是「先積分再取絕對值」不會超過「先取絕對值再積分」。招牌定理是 `abs_integral_le`；為了讓 `∫ |f|` 有意義，先證明輔助定理 `continuousOn_abs`（`f` 連續 ⇒ `|f|` 連續）。這個不等式是「估計積分大小」最常用的工具，後面第 73 章（`TermwiseSeries`）、第 134 章（`Leibniz`）、第 142 章（`RiemannLebesgue`）、第 164 章（`Weierstrass`）、第 169 章（`SegIntAlg`）都會用到。

## 數學背景

### 為什麼叫「三角不等式」

有限和的三角不等式是 `|x₁ + x₂ + … + xₙ| ≤ |x₁| + |x₂| + … + |xₙ|`：正負號可能互相抵消，所以「和的絕對值」比較小。積分本質上是「很多很多小項的和」（第 57 章用 Riemann 和的極限定義積分），所以同樣的不等式也對積分成立。

例子：`f(x) = x` 在 `[−1, 1]` 上，`∫ f = 0`（左右抵消），但 `∫ |f| = 1`。確實 `|0| ≤ 1`。

### 紙筆證明

關鍵是對每個實數 `y` 都有 `−|y| ≤ y ≤ |y|`。所以對每個 `x ∈ [a, b]`：

```
−|f(x)| ≤ f(x) ≤ |f(x)|
```

用積分的**單調性**（被積函數比較大，積分就比較大）兩邊同時積分：

```
−∫|f| ≤ ∫f ≤ ∫|f|
```

而「`−M ≤ y ≤ M`」正好就是「`|y| ≤ M`」，證畢。

唯一的技術細節是：第 57 章的單調性與線性定理都要求被積函數**連續**（這樣積分才保證存在），所以要先證 `|f|` 連續。這用到「反向三角不等式」`||u| − |v|| ≤ |u − v|`：`|f|` 在兩點的差距不會超過 `f` 在兩點的差距，所以 `f` 的 ε-δ 連續性直接傳給 `|f|`。

## 定義與符號

本章沒有新定義。沿用：

- 第 4 章（`Order`）的絕對值 `LinearOrderedField.abs`：

```lean
noncomputable def abs (x : F) : F := if 0 ≤ x then x else -x
```

- 第 13 章（`Limits`）的 ε-δ 極限 `TendsTo`，以及由它定義的 `ContinuousAt`、`ContinuousOn`：

```lean
def TendsTo (f : X → F) (a : X) (L : F) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ≠ a → dist x a < δ → abs (f x - L) < ε
```

  在實數上 `dist x a = abs (x - a)`。`ContinuousAt f x` 就是 `TendsTo f x (f x)`。

- 第 57 章（`Integral`）的 `integral`、`integral_mono`、`integral_const_mul`；第 58 章（`IntegralCS`）的 `continuousOn_const_mul`。

## 招牌定理精講

### 定理：`Minilib.Integral.continuousOn_abs`

- **Lean 敘述**：

```lean
theorem continuousOn_abs {f : Real → Real} {a b : Real} (hf : ContinuousOn f a b) :
    ContinuousOn (fun x => LinearOrderedField.abs (f x)) a b := fun x h1 h2 ε hε => by
```

- **白話翻譯**：若 `f` 在 `[a, b]` 上連續，則 `|f|`（函數 `x ↦ |f(x)|`）也在 `[a, b]` 上連續。

- **證明思路**：固定 `[a, b]` 中的一點 `x` 和容許誤差 `ε > 0`。因為 `f` 在 `x` 連續，有 `δ > 0` 使得 `|y − x| < δ`（且 `y ≠ x`）時 `|f(y) − f(x)| < ε`。對同一個 `δ`：

  ```
  ||f(y)| − |f(x)|| ≤ |f(y) − f(x)| < ε
  ```

  所以同一個 `δ` 也適用於 `|f|`。

- **Lean 證明逐段解說**：

```lean
fun x h1 h2 ε hε => by
  obtain ⟨δ, hδ, h⟩ := hf x h1 h2 ε hε
  exact ⟨δ, hδ, fun y hy hd => lt_of_le_of_lt (abs_abs_sub_le _ _) (h y hy hd)⟩
```

  - `fun x h1 h2 ε hε => by …`：把 `ContinuousOn` 與 `TendsTo` 的定義一路「展開」吃進參數：點 `x`、`a ≤ x`（`h1`）、`x ≤ b`（`h2`）、誤差 `ε` 與 `0 < ε`（`hε`）。剩下要證的是「存在 `δ`……」。
  - `obtain ⟨δ, hδ, h⟩ := hf x h1 h2 ε hε`：把 `f` 在 `x` 的連續性用在同一個 `ε` 上，拆出 `δ`、`0 < δ`、以及性質 `h`（`y ≠ x`、`dist y x < δ` ⇒ `|f y − f x| < ε`）。
  - `exact ⟨δ, hδ, …⟩`：用同一個 `δ` 回答。第三個分量對每個 `y` 用 `lt_of_le_of_lt`（`p ≤ q` 且 `q < r` ⇒ `p < r`）把第 4 章的反向三角不等式 `abs_abs_sub_le`（`||u| − |v|| ≤ |u − v|`）和 `h y hy hd` 串起來。

### 定理：`Minilib.Integral.abs_integral_le`

- **Lean 敘述**：

```lean
theorem abs_integral_le {f : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b) :
    LinearOrderedField.abs (integral f a b) ≤ integral (fun x => LinearOrderedField.abs (f x)) a b := by
```

- **白話翻譯**：`hab` 說區間方向正確（`a ≤ b`），`hf` 說 `f` 在 `[a, b]` 上連續。結論：`|∫ₐᵇ f| ≤ ∫ₐᵇ |f|`。

- **證明思路**：如「數學背景」所述，分別證 `∫ f ≤ ∫ |f|` 與 `−∫ |f| ≤ ∫ f`，再合併成絕對值不等式。

- **Lean 證明逐段解說**：

```lean
  have hc := continuousOn_abs hf
  have h1 := integral_mono hab hf hc (fun x _ _ => le_abs_self (f x))
```

`hc`：`|f|` 連續（用上一個定理）。`h1`：由逐點的 `f(x) ≤ |f(x)|`（第 4 章 `le_abs_self`）與積分單調性 `integral_mono` 得到 `∫ f ≤ ∫ |f|`。

```lean
  have h2 := integral_mono hab (continuousOn_const_mul (-1) hc) hf
    (fun x _ _ => by have := neg_le_abs_self (f x); grind)
```

`h2`：比較函數 `(−1)·|f|` 與 `f`。`continuousOn_const_mul (-1) hc`（第 58 章）提供 `(−1)·|f|` 的連續性；逐點不等式 `(−1)·|f(x)| ≤ f(x)` 由 `neg_le_abs_self`（`−y ≤ |y|`）經 `grind` 移項得到。結論是 `∫ (−1)·|f| ≤ ∫ f`。

```lean
  rw [integral_const_mul _ hab hc] at h2
  grind [LinearOrderedField.abs]
```

用線性 `integral_const_mul` 把 `h2` 的左邊改寫成 `(−1)·∫ |f|`。最後 `grind [LinearOrderedField.abs]`：把 `abs` 的定義（`if 0 ≤ x then x else -x`）提供給 `grind`，它會對 `0 ≤ ∫ f` 是否成立分情況，配合 `h1`、`h2` 兩個線性不等式完成證明。

## 其他定理一覽

本章只有上面兩個定理，沒有其他定理。

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `continuousOn_abs` | `f` 連續 ⇒ `|f|` 連續 | 同一個 `δ`，配合反向三角不等式 `abs_abs_sub_le` |
| `abs_integral_le` | `|∫ f| ≤ ∫ |f|` | 兩次積分單調性 + 線性 + `grind` 展開 `abs` |

## 本章值得注意的 Lean 寫法

- **把定義「吃進」`fun` 參數**：`ContinuousOn f a b` 展開是 `∀ x, a ≤ x → x ≤ b → ContinuousAt f x`，而 `ContinuousAt` 又展開成 `∀ ε, 0 < ε → ∃ δ, …`。Lean 允許直接寫 `fun x h1 h2 ε hε => …`，一次接收這五個參數，不需要先手動 `unfold`。這是因為 `def` 定義在型別檢查時可以自動展開（definitional unfolding）。
- **`obtain ⟨δ, hδ, h⟩ := …`**：把「存在 `δ` 使得 A 且 B」這種證明拆開，取出見證 `δ` 和兩個性質（見第 1 章）。
- **匿名建構子 `⟨δ, hδ, …⟩`**：反過來，用三個分量組出「存在 `δ` 使得 A 且 B」的證明。
- **`grind [LinearOrderedField.abs]`**：中括號裡給 `grind` 額外的提示。放入一個定義名稱，表示允許 `grind` 展開這個定義。`abs` 是 `if … then … else …`，`grind` 會自動對條件分情況處理。
- **`rw [...] at h2`**：在假設（而不是目標）上改寫。

## 小結

本章用「`−|f| ≤ f ≤ |f|` 加上積分單調性」證明了 `|∫ f| ≤ ∫ |f|`，並順帶得到 `|f|` 的連續性。這個不等式讓我們能用「被積函數的大小」控制「積分的大小」，是後續分析章節的常用工具：第 73 章（`TermwiseSeries`，逐項積分）、第 134 章（`Leibniz`）、第 142 章（`RiemannLebesgue`）、第 164 章（`Weierstrass`）、第 169 章（`SegIntAlg`）都直接 `import` 本章。
