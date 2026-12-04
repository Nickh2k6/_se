# 第 132 章　Fubini：矩形上累次積分可以交換順序

> 原始檔：`Minilib/Fubini.lean`（約 236 行）　依賴：`Integral`（第 57 章）、`PowerSeries`（第 40 章）　新增公理：無

## 本章重點

本章證明 **Fubini 定理**（富比尼定理）的一個簡化版本：若 `f(x, y)` 在矩形 `[a, b] × [c, d]` 上**一致連續**，則

`∫ₐᵇ ( ∫_cᵈ f(x, y) dy ) dx = ∫_cᵈ ( ∫ₐᵇ f(x, y) dx ) dy`，

也就是「先對 `y` 積再對 `x` 積」和「先對 `x` 積再對 `y` 積」結果相同。

招牌定理是 `fubini`；為了證明它，本章先建立了一套「用一致連續模直接處理等分 Riemann 和」的工具：`R_tendsTo'`（Riemann 和收斂到積分）、`R_approx`（Riemann 和與積分的誤差估計）、`R_eq_sum`（Riemann 和寫成有限和）、`R_R_comm`（雙重 Riemann 和可交換順序）。下一章的 Green 定理（第 133 章）與第 148 章（`EVT2`）會用到本章。

## 數學背景

### 什麼是累次積分？

對兩個變數的函數 `f(x, y)`，「累次積分」（iterated integral）是一次積一個變數：

- 先固定 `x`，把 `f(x, ·)` 當成 `y` 的函數，在 `[c, d]` 上積分，得到一個只跟 `x` 有關的數 `F(x) = ∫_cᵈ f(x, y) dy`；
- 再把 `F` 在 `[a, b]` 上積分。

Fubini 定理說：先積 `x` 或先積 `y` 都一樣，都等於「`f` 圖形下方的體積」。

例：`f(x, y) = x·y` 在 `[0,1] × [0,2]`。先積 `y`：`∫₀² xy dy = 2x`，再積 `x`：`∫₀¹ 2x dx = 1`。先積 `x`：`∫₀¹ xy dx = y/2`，再積 `y`：`∫₀² y/2 dy = 1`。兩者相同。

### 為什麼需要「一致連續」？

**一致連續**（uniformly continuous）的意思是：對任何誤差 `ε > 0`，可以找到**一個共同的** `δ > 0`，使得區域中任意兩點只要距離 `< δ`，函數值就相差 `≤ ε`。這個 `δ` 不依賴於在哪一點，所以叫「一致」。這裡把「給 `ε` 就能拿到 `δ`」的資料稱為**一致連續模**。

本庫的 `ContinuousOn f a b`（第 13 章）要求在端點 `a`、`b` 也是**雙側**連續（也就是函數在區間外也要有定義且連續）。可是一個只在矩形上有意義的二元函數，它的切片未必滿足這個要求。所以本章改用一致連續模，並且**直接處理等分 Riemann 和**，繞開 `ContinuousOn`。

### 紙筆證明的想法

本庫的積分是「等分 Riemann 和的極限」（第 57 章）。把 `[a, b]` 與 `[c, d]` 各切成 `n + 1` 等份，格點為 `xᵢ`、`yⱼ`，步長為 `h`、`k`。

1. 外層積分 `∫ₐᵇ F` 與它的 Riemann 和 `Σᵢ F(xᵢ) h` 很接近。
2. 每一個 `F(xᵢ) = ∫_cᵈ f(xᵢ, y) dy` 又與內層 Riemann 和 `Σⱼ f(xᵢ, yⱼ) k` 很接近，所以 `Σᵢ F(xᵢ) h ≈ Σᵢ Σⱼ f(xᵢ, yⱼ) k h`。
3. **有限的雙重和可以交換求和順序**：`Σᵢ Σⱼ = Σⱼ Σᵢ`。
4. 對另一個累次積分做同樣的事（1、2 步反過來）。

把四段誤差串起來，兩個累次積分的差 `|I₁ − I₂|` 不超過 `ε·K`（`K` 是只跟 `a, b, c, d` 有關的常數）。因為 `ε` 可以任意小，所以 `I₁ = I₂`。

關鍵點：所有誤差都能控制，是因為一致連續給了一個**對所有點都有效**的 `δ`。

## 定義與符號

### `UnifOn`：區間上的一致連續模

```lean
def UnifOn (f : Real → Real) (a b : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b → abs (p - q) < δ →
    abs (f p - f q) ≤ ε
```

- 對每個 `ε > 0` 存在 `δ > 0`，使 `[a, b]` 中任兩點 `p, q` 只要 `|p − q| < δ`，就有 `|f(p) − f(q)| ≤ ε`。
- 注意它**只看 `[a, b]` 內部的點**，不管區間外的 `f`。

### `UnifOn2`：矩形上的一致連續模

```lean
def UnifOn2 (f : Real → Real → Real) (a b c d : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x x' y y', a ≤ x → x ≤ b → a ≤ x' → x' ≤ b →
    c ≤ y → y ≤ d → c ≤ y' → y' ≤ d → abs (x - x') < δ → abs (y - y') < δ →
    abs (f x y - f x' y') ≤ ε
```

- `f : Real → Real → Real` 是兩個變數的函數（Lean 用「柯里化」，`f x y` 就是 `f(x, y)`）。
- 對每個 `ε > 0` 存在 `δ > 0`，使矩形中任意兩點 `(x, y)`、`(x', y')`，只要 `x` 方向差 `< δ` **且** `y` 方向差 `< δ`，函數值就相差 `≤ ε`。
- 前提很長，依序是：`x, x' ∈ [a, b]`、`y, y' ∈ [c, d]`、`|x − x'| < δ`、`|y − y'| < δ`。

### 沿用的符號

- `R f a b n`：把 `[a, b]` 切成 `n + 1` 等份的左端點 Riemann 和（第 57 章）。
- `step a b n = (b − a)·(n + 1)⁻¹`：等分的步長。
- `sumRange u N = u 0 + u 1 + ⋯ + u (N−1)`：有限和（第 6 章 `Binomial`）。
- `integral f a b`：定義為「若 `R f a b` 收斂，取其極限；否則取 0」。

## 招牌定理精講

### 定理：`Minilib.Integral.R_R_comm`（雙重 Riemann 和可交換）

這是整個證明裡唯一「真正交換順序」的地方，所以先看它。

- **Lean 敘述**：

```lean
theorem R_R_comm (f : Real → Real → Real) (a b c d : Real) (n : Nat) :
    R (fun x => R (f x) c d n) a b n = R (fun y => R (fun x => f x y) a b n) c d n := by
```

- **白話翻譯**：在固定的分割數 `n` 下，「先對 `y` 作 Riemann 和、再對 `x` 作 Riemann 和」等於「先對 `x`、再對 `y`」。也就是 `Σᵢ (Σⱼ f(xᵢ, yⱼ) k) h = Σⱼ (Σᵢ f(xᵢ, yⱼ) h) k`。
- **證明思路**：把兩個 Riemann 和都展開成 `sumRange`，把外層的乘數 `h` 乘進內層和裡，然後用有限雙重和的交換律 `sumRange_comm`，最後每一項用乘法交換律對齊。
- **Lean 證明逐段解說**：

```lean
  rw [R_eq_sum, R_eq_sum]
  simp only [R_eq_sum, sumRange_mul]
  rw [sumRange_comm]
  exact sumRange_congr fun j _ => sumRange_congr fun i _ => by grind
```

  - `rw [R_eq_sum, R_eq_sum]`：把兩邊外層的 `R` 換成 `sumRange (fun i => … * step …) (n + 1)`。
  - `simp only [R_eq_sum, sumRange_mul]`：內層（在 `fun` 裡面，`rw` 進不去）的 `R` 也用 `simp` 換掉；`sumRange_mul` 是 `(Σ fₖ)·c = Σ (fₖ·c)`，把外層步長乘進內層和。
  - `rw [sumRange_comm]`：第 40 章的交換律 `Σᵢ Σⱼ F i j = Σⱼ Σᵢ F i j`。
  - 最後對每個 `j`、每個 `i`（`sumRange_congr` 說「逐項相等 ⇒ 和相等」），剩下的是 `f(xᵢ,yⱼ)·k·h = f(xᵢ,yⱼ)·h·k` 一類的等式，由 `grind` 處理。

### 定理：`Minilib.Integral.R_approx`（Riemann 和的誤差估計）

- **Lean 敘述**：

```lean
theorem R_approx {f : Real → Real} {a b ε δ : Real} (hab : a ≤ b) (hu : UnifOn f a b) (hε : 0 ≤ ε)
    (hmod : ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b → abs (p - q) < δ → abs (f p - f q) ≤ ε)
    (hδ : 0 < δ) {n : Nat} (hn : step a b n < δ) :
    abs (R f a b n - integral f a b) ≤ (ε + ε) * (b - a) := by
```

- **白話翻譯**：`f` 在 `[a, b]` 上有一致連續模（`hu`）；`hmod` 說 `δ` 是對應 `ε` 的模（距離 `< δ` ⇒ 函數差 `≤ ε`）；第 `n` 個等分的步長 `< δ`（`hn`）。結論：此時的 Riemann 和與積分相差不超過 `2ε(b − a)`。
- **證明思路**：Riemann 和數列 `R f a b m` 收斂到積分（`R_tendsTo'`）。對每個夠大的 `m`，`R f a b n` 和 `R f a b m` 都是「每段 `< δ`」的分割，由第 57 章的 `rsum_close`，兩者差 `≤ 2ε(b − a)`。取極限，`|R f a b n − ∫f| ≤ 2ε(b − a)`。
- **Lean 證明逐段解說**：

```lean
  obtain ⟨N, hN⟩ := step_small a b hδ
  have hlim := seq_add (seq_const (R f a b n)) (seq_neg (seq_shift' N (R_tendsTo' hab hu)))
  refine abs_le_of_tendsTo hlim (fun m => ?_)
  exact rsum_close hε hmod (unif_sorted' hab n) (unif_sorted' hab (m + N))
    (unif_fine hn a (n + 1)) (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN (m + N) (Nat.le_add_left N m))) a _)
    (unif_last a b n) (unif_last a b _)
```

  - `step_small`：存在 `N` 使第 `N` 個之後的步長都 `< δ`。
  - `hlim`：數列 `m ↦ R f a b n − R f a b (m + N)` 收斂到 `R f a b n − ∫f`。這裡把常數數列（`seq_const`）與「平移 `N` 項後取負號」的數列（`seq_shift'`、`seq_neg`）相加（`seq_add`）。
  - `abs_le_of_tendsTo`：若數列每一項的絕對值都 `≤ K`，極限的絕對值也 `≤ K`。所以只要證每一項 `|R f a b n − R f a b (m+N)| ≤ 2ε(b − a)`。
  - 這正是 `rsum_close`：它要求兩個分割都是排好序的（`unif_sorted'`）、每段 `< δ`（`unif_fine`）、終點都是 `b`（`unif_last`）。

### 定理：`Minilib.Integral.fubini`

- **Lean 敘述**：

```lean
theorem fubini {f : Real → Real → Real} {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hu : UnifOn2 f a b c d) :
    integral (fun x => integral (f x) c d) a b = integral (fun y => integral (fun x => f x y) a b) c d := by
```

- **白話翻譯**：`a ≤ b`、`c ≤ d`，`f` 在矩形 `[a, b] × [c, d]` 上一致連續（`hu`）。結論：`∫ₐᵇ (∫_cᵈ f(x, y) dy) dx = ∫_cᵈ (∫ₐᵇ f(x, y) dx) dy`。
  - 左邊 `fun x => integral (f x) c d` 就是 `F(x) = ∫_cᵈ f(x, ·)`。
  - 右邊 `fun y => integral (fun x => f x y) a b` 就是 `G(y) = ∫ₐᵇ f(·, y)`。
- **證明思路**：設 `I₁ = ∫ₐᵇ F`、`I₂ = ∫_cᵈ G`。
  1. 先證 `F`、`G` 本身也有一致連續模（`integral_unifOn`），這樣才能對它們用 `R_approx`。
  2. 證明 `|I₁ − I₂| ≤ ε·K` 對所有 `ε > 0` 成立（`K` 是固定常數），由 `eq_zero_of_abs_le` 得 `I₁ − I₂ = 0`。
  3. 對給定的 `ε`，取一個夠大的 `n`，讓兩個方向的步長都夠小，然後用四段誤差估計：
     - `e1`：`|R(F) − I₁|`（外層，`R_approx`）
     - `e2`：`|R(F) − 雙重和|`（內層逐點近似，`abs_R_sub_le` + `R_approx`）
     - `e3`：`|交換後的雙重和 − R(G)|`（同上，另一方向）
     - `e4`：`|R(G) − I₂|`（外層，`R_approx`）
     中間用 `R_R_comm` 把雙重和交換順序。
- **Lean 證明逐段解說**：

```lean
  have hF := hu.integral_unifOn hcd
  have hG := hu.swap.integral_unifOn hab
  have hba : 0 ≤ b - a := by grind
  have hdc : 0 ≤ d - c := by grind
```

第 1 步。`hF`：`F(x) = ∫_cᵈ f(x, ·)` 在 `[a, b]` 上一致連續。`hu.swap` 是把 `f(x, y)` 換成 `(y, x) ↦ f(x, y)` 之後仍一致連續（`UnifOn2.swap`），再套同一個引理就得到 `G` 在 `[c, d]` 上一致連續。

```lean
  refine sub_eq_zero (eq_zero_of_abs_le (K := (d - c + 1 + (d - c)) * (b - a) + (b - a + 1 + (b - a)) * (d - c)
    + ((d - c + 1 + (d - c)) * (b - a) + (b - a + 1 + (b - a)) * (d - c)))
    (by -- …（省略：證明 K ≥ 0）
        grind) fun ε hε => ?_)
```

第 2 步。`eq_zero_of_abs_le`（第 57 章）：「若對每個 `ε > 0` 都有 `|x| ≤ ε·K`（`K ≥ 0`），則 `x = 0`」。這裡 `x = I₁ − I₂`，`sub_eq_zero` 再把 `I₁ − I₂ = 0` 轉成 `I₁ = I₂`。常數 `K` 被明確寫出來，它正是四段誤差上界加起來除以 `ε` 的結果（大約是 `8(b − a)(d − c)` 再加上一些來自 `+1` 的修正項）。`refine … ?_` 留下的目標是：對任意 `ε > 0`，證 `|I₁ − I₂| ≤ ε·K`。

```lean
  obtain ⟨δ, hδ, hmod⟩ := hu ε hε
  obtain ⟨δF, hδF, hmodF⟩ := hF (ε * (d - c + 1)) (mul_pos hε (by grind))
  obtain ⟨δG, hδG, hmodG⟩ := hG (ε * (b - a + 1)) (mul_pos hε (by grind))
  obtain ⟨N1, hN1⟩ := step_small a b (lt_min hδ hδF)
  obtain ⟨N2, hN2⟩ := step_small c d (lt_min hδ hδG)
```

第 3 步之一：取出三個模。`δ` 是 `f` 對 `ε` 的模；`δF` 是 `F` 對 `ε(d − c + 1)` 的模；`δG` 是 `G` 對 `ε(b − a + 1)` 的模。然後找 `N1` 讓 `[a, b]` 的步長小於 `min(δ, δF)`、`N2` 讓 `[c, d]` 的步長小於 `min(δ, δG)`。之後統一用 `n = N1 + N2`，它同時大於 `N1` 和 `N2`，兩個方向都夠細。接下來幾行 `hs1`、`hs1a`、… 只是把「步長 `< min(…)`」拆成「`< δ`」與「`< δF`」等。

```lean
  have e1 := R_approx hab hF (le_of_lt (mul_pos hε (by grind))) hmodF hδF hs1b
  have e4 := R_approx hcd hG (le_of_lt (mul_pos hε (by grind))) hmodG hδG hs2b
```

外層估計 `e1`、`e4`：直接對 `F`、`G` 用 `R_approx`。

```lean
  have e2 := abs_R_sub_le (f := fun x => integral (f x) c d) (g := fun x => R (f x) c d (N1 + N2)) hab
    (fun x hx1 hx2 => by
      have := R_approx hcd (hu.unifOn hx1 hx2) (le_of_lt hε) (hu.slice hx1 hx2 hmod hδ) hδ hs2a
      rwa [abs_sub_swap] at this) (N1 + N2)
```

內層估計 `e2`：`abs_R_sub_le` 說「兩個函數逐點相差 `≤ η` ⇒ 它們的 Riemann 和相差 `≤ η(b − a)`」。這裡兩個函數是 `x ↦ ∫_cᵈ f(x, ·)` 和 `x ↦ (f(x, ·) 的 Riemann 和)`；逐點相差的估計又是對切片 `f(x, ·)` 用 `R_approx`（`hu.unifOn` 給切片的一致連續性，`hu.slice` 說同一個 `δ` 對切片也有效）。`rwa [abs_sub_swap] at this` 把 `|A − B|` 換成 `|B − A|` 再直接結束（`rwa` = `rw` 之後 `assumption`）。`e3` 對稱地處理另一個方向，省略。

```lean
  rw [R_R_comm] at e2
  refine le_trans _ _ _ (abs_chain e1 e2 e3 e4) (le_of_eq ?_)
  grind
```

收尾：`R_R_comm` 把 `e2` 中的雙重和交換成「先 `x` 後 `y`」的版本，這樣 `e2` 的右端點剛好是 `e3` 的左端點。`abs_chain` 把四段 `|A − I₁| ≤ p`、`|A − S| ≤ q`、`|S − B| ≤ r`、`|B − I₂| ≤ s` 串成 `|I₁ − I₂| ≤ p + q + r + s`（三角不等式）。最後 `p + q + r + s = ε·K` 是純代數，交給 `grind`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `R_cauchy'` | 有一致連續模 ⇒ 等分 Riemann 和數列收斂 | 證它是 Cauchy 數列（`tendsTo_of_cauchy`），兩項之差用 `rsum_close` 估計，`ε` 預先除以 `2(b − a + 1)` |
| `R_tendsTo'` | 有一致連續模 ⇒ `R f a b n → ∫ₐᵇ f` | 展開 `integral` 的定義，存在極限所以 `if` 走第一支，再用 `Classical.choose_spec` |
| `rsum_unifPts` | 等分點 `a+h, …, a+nh` 上的 Riemann 和 = `Σ_{i<n} f(a + i h)·h` | 對 `n` 結構遞迴，用 `sumRange_shift` 拆出首項 |
| `R_eq_sum` | `R f a b n = Σ_{i<n+1} f(a + i·step)·step` | `rsum_unifPts` 的特例 |
| `step_mul` | `(n + 1)·step a b n = b − a` | 由 `unif_last`（終點是 `b`）與 `unif_lastPt` 推出 |
| `abs_sum_le` | `|uᵢ| ≤ B`、`h ≥ 0` ⇒ `|Σ_{i<N} uᵢ h| ≤ B·(N h)` | 對 `N` 歸納，三角不等式 |
| `sumRange_neg'` | `Σ (−uᵢ) = −Σ uᵢ` | 對 `N` 歸納 |
| `unif_pt_mem` | 等分點 `a + i·step`（`i ≤ n+1`）都在 `[a, b]` 內 | `step ≥ 0` 加上 `step_mul`，`grind` |
| `abs_R_sub_le` | `[a, b]` 上 `|f − g| ≤ ε` ⇒ `|R f − R g| ≤ ε(b − a)` | 兩個和合併成一個差的和，再用 `abs_sum_le` 與 `step_mul` |
| `abs_sub_swap` | `|x − y| = |y − x|` | `grind [abs]` |
| `abs_chain` | 四段估計串成一段（三角不等式） | `abs_le` 拆成上下界，`grind` |
| `UnifOn2.swap` | `f(x, y)` 一致連續 ⇒ `(y, x) ↦ f(x, y)` 一致連續 | 同一個 `δ`，把前提的順序重排 |
| `UnifOn2.slice` | 矩形的模 `δ` 對每個切片 `f(x, ·)` 也有效 | 取 `x' = x`，`|x − x| = 0 < δ` |
| `UnifOn2.unifOn` | 切片 `f(x, ·)` 在 `[c, d]` 上一致連續 | 由 `slice` 直接得到 |
| `UnifOn2.integral_unifOn` | `x ↦ ∫_cᵈ f(x, ·)` 在 `[a, b]` 上一致連續 | 對 `ε' = ε/(d − c + 1)` 取模，兩個積分之差 = 兩個 Riemann 和之差的極限，用 `abs_R_sub_le` 估計 |

## 本章值得注意的 Lean 寫法

- **`hu.swap`、`hu.unifOn`、`hu.slice`（點記法）**：定理名稱叫 `UnifOn2.swap`，而 `hu : UnifOn2 f a b c d`，Lean 允許寫成 `hu.swap`，自動把 `hu` 當成第一個型別是 `UnifOn2 …` 的參數。這讓「從一個假設推出新性質」寫起來很自然。
- **`refine … ?_`**：`refine` 像 `exact`，但允許留下 `?_` 當「之後再證」的洞。`fubini` 用它先套上 `eq_zero_of_abs_le` 的整體框架，把「對每個 `ε` 的估計」留到後面。
- **`(K := …)`**：具名引數，直接指定 `eq_zero_of_abs_le` 的常數 `K`。
- **`simp only [R_eq_sum, sumRange_mul]` vs. `rw`**：`rw` 無法改寫在 `fun x => …`（λ 抽象）裡面、依賴綁定變數的式子；`simp only` 可以。`R_R_comm` 中內層的 `R` 就在 `fun` 裡，所以要用 `simp only`。
- **`rwa [h] at this`**：`rw [h] at this` 之後立刻 `assumption`（用現有假設關閉目標）。
- **`unfold integral; simp only [h, ↓reduceDIte]`**（在 `R_tendsTo'`）：`integral` 是 `if h : ∃ L, … then Classical.choose h else 0`。`unfold` 把定義展開，`simp only [h, ↓reduceDIte]` 用「條件成立」把 `if` 化簡成第一支，留下 `Classical.choose h`；最後 `Classical.choose_spec h` 說「選出來的那個 `L` 確實是極限」。
- **結構遞迴的定理**（`rsum_unifPts`、`abs_sum_le`）：用 `| _, 0 => …`、`| a, n + 1 => …` 的模式匹配寫證明，並在第二支裡呼叫自己（`rsum_unifPts f h (a + h) n`），等於數學歸納法。
- **`constructor <;> grind`**：`constructor` 把 `A ∧ B` 拆成兩個目標，`<;>` 表示「對產生的每個目標都執行後面的 tactic」。

## 小結

本章用「直接處理等分 Riemann 和＋一致連續模」的方法證明了矩形上的 Fubini 定理：兩個累次積分都被同一個雙重有限和逼近，而有限和交換順序是平凡的。順帶得到的 `UnifOn`、`R_tendsTo'`、`R_approx` 等工具，以及 Fubini 本身，會在第 133 章（`Green`，平面上的 Green 定理）和第 148 章（`EVT2`）中使用。
