# 第 134 章　Leibniz：Leibniz 級數 π/4 = 1 − 1/3 + 1/5 − ⋯

> 原始檔：`Minilib/Leibniz.lean`（約 259 行）　依賴：`Polar`（第 66 章）、`IntegralMVT`（第 131 章）、`Green`（第 133 章）、`IntegralAbs`（第 59 章）　新增公理：無

## 本章重點

本章證明著名的 **Leibniz 級數**（萊布尼茲級數）：

`π/4 = 1 − 1/3 + 1/5 − 1/7 + ⋯ = Σ_{k≥0} (−1)ᵏ/(2k + 1)`。

而且不只證明收斂，還給出**明確的誤差界**：前 `n` 項部分和與 `π/4` 的差不超過 `1/(2n + 1)`（`leibniz_error`）。

證明路線是經典的「積分法」：
1. 用變數變換 `t = tan x` 算出 `∫₀¹ dt/(1 + t²) = π/4`（`integral_arctan_one`）。
2. 把 `1/(1 + t²)` 展開成有限幾何級數加餘項，逐項積分得到 Leibniz 部分和，餘項的積分不超過 `∫₀¹ t²ⁿ dt = 1/(2n+1)`。

過程中本章還定義了 `π/4`（`qpi`）與正切函數 `tanR`，並證明 `(tan x)' = 1/cos² x`。注意：本章的「Leibniz」指的是**級數**，不是「積分號下求導」的 Leibniz 法則。

## 數學背景

### 為什麼 `∫₀¹ 1/(1+t²) dt = π/4`？

微積分課本說 `(arctan t)' = 1/(1 + t²)`，所以 `∫₀¹ = arctan 1 − arctan 0 = π/4`。不過本庫**沒有定義 arctan**。本章的做法改用變數變換：令 `t = tan x`，`x` 從 `0` 走到 `π/4`，則

- `dt = (1/cos² x) dx`；
- `1 + tan² x = 1/cos² x`，所以 `1/(1 + t²) · dt = cos² x · (1/cos² x) dx = 1 dx`。

於是 `∫₀¹ dt/(1+t²) = ∫₀^{π/4} 1 dx = π/4`。

但這裡又遇到一個問題：第 130 章的變數變換公式 `integral_subst` 需要 `f` 的一個**處處可微的反導數** `F`，而我們沒有 arctan。本章的巧妙之處是：**直接拿積分本身當反導數**，`F(y) = ∫_c^y f`。由微積分基本定理第一部分（`ftc1`，第 72 章），只要 `y > c`，`F'(y) = f(y)`。這就是 `integral_subst_local`（局部的變數變換）。

### 幾何級數拆解

對任意 `r ≠ 1`，有限幾何級數公式 `1 + r + ⋯ + rⁿ⁻¹ = (1 − rⁿ)/(1 − r)`。取 `r = −t²`：

`1/(1 + t²) = Σ_{k<n} (−t²)ᵏ + (−t²)ⁿ/(1 + t²)`。

兩邊從 0 積到 1：

- 左邊 `= π/4`；
- 第一項逐項積分：`∫₀¹ (−t²)ᵏ dt = (−1)ᵏ ∫₀¹ t²ᵏ dt = (−1)ᵏ/(2k + 1)`，加起來就是 Leibniz 部分和；
- 餘項：`|(−t²)ⁿ/(1+t²)| ≤ t²ⁿ`，所以 `|∫₀¹ 餘項| ≤ ∫₀¹ t²ⁿ dt = 1/(2n + 1)`。

因此 `|π/4 − 部分和| ≤ 1/(2n + 1) → 0`。

### 小例子

`n = 2`：部分和 `1 − 1/3 = 0.667`，`π/4 ≈ 0.785`，差約 `0.118 ≤ 1/5 = 0.2`。✓。這個級數收斂得很慢，要誤差 `< 0.001` 需要約 500 項。

## 定義與符號

```lean
noncomputable def qpi : Real := halfPi * inv (1 + 1)
```

`qpi` 就是 `π/4`：`halfPi`（`π/2`，第 65 章定義為 `cos` 的第一個正零點）乘以 `1/2`。`noncomputable` 表示它無法被實際計算（因為 `halfPi` 是用選擇公理挑出來的）。

```lean
noncomputable def tanR (x : Real) : Real := sin x / cos x
```

正切函數 `tan x = sin x / cos x`。名稱加 `R` 是為了避免與其他名稱衝突。

```lean
noncomputable def atanD (u : Real) : Real := inv (1 + u * u)
```

`atanD u = 1/(1 + u²)`，也就是 arctan 的導數（名稱中的 `D` 代表 derivative）。

此外用到：
- `partialSum u n = u 0 + u 1 + ⋯ + u (n−1)`（第 18 章 `Series`）。
- `npow x n = xⁿ`；`npow (-1) k = (−1)ᵏ`。
- `SeqTendsTo u L`：數列 `u` 收斂到 `L`，即 `∀ ε > 0, ∃ N, ∀ n ≥ N, |u n − L| < ε`（第 17 章）。

## 招牌定理精講

### 定理：`Minilib.Trig.integral_subst_local`（局部的變數變換）

- **Lean 敘述**：

```lean
theorem integral_subst_local {f g g' : Real → Real} (hf : ∀ x, ContinuousAt f x) {a b c : Real} (hab : a ≤ b)
    (hg : ∀ x, a ≤ x → x ≤ b → HasDerivAt g x (g' x)) (hgc : ∀ x, a ≤ x → x ≤ b → c < g x)
    (hcont : ContinuousOn (fun x => f (g x) * g' x) a b) :
    integral (fun x => f (g x) * g' x) a b = integral f c (g b) - integral f c (g a) := by
```

- **白話翻譯**：
  - `hf`：`f` 處處連續。
  - `hg`：`g` 在 `[a, b]` 上每點可微，導數為 `g'`。
  - `hgc`：在 `[a, b]` 上，`g(x)` 都**嚴格大於**某個常數 `c`。
  - `hcont`：被積函數 `f(g(x))·g'(x)` 在 `[a, b]` 上連續。
  - 結論：`∫ₐᵇ f(g(x)) g'(x) dx = ∫_c^{g(b)} f − ∫_c^{g(a)} f`。
- **證明思路**：令 `F(y) = ∫_c^y f`。對 `y > c`，由 `ftc1`（在區間 `[c, y + 1]` 上，`y` 是內點），`F'(y) = f(y)`。再用鏈式法則，`(F ∘ g)'(x) = f(g(x))·g'(x)`，最後套 `ftc2`。它和第 130 章的 `integral_subst` 的差別在於：反導數 `F` 只需要在 `y > c` 的地方可微，而不是處處可微。
- **Lean 證明逐段解說**：

```lean
  have hF : ∀ y, c < y → HasDerivAt (fun y => integral f c y) y (f y) := fun y hy =>
    ftc1 (b := y + 1) (fun x _ _ => hf x) hy (by grind)
```

`ftc1`（第 72 章）：`f` 在 `[a, b]` 連續、`a < x < b` ⇒ `(∫ₐˣ f)' = f(x)`。這裡區間取 `[c, y + 1]`，`y` 嚴格介於 `c` 和 `y + 1` 之間（`hy` 與 `by grind`）。

```lean
  have hd : ∀ x, a ≤ x → x ≤ b → HasDerivAt (fun x => integral f c (g x)) x (f (g x) * g' x) := fun x h1 h2 =>
    deriv_comp (g := fun y => integral f c y) (hg x h1 h2) (hF _ (hgc x h1 h2))
```

鏈式法則：`x ↦ ∫_c^{g(x)} f` 的導數是 `f(g(x))·g'(x)`。

```lean
  exact ftc2 (F := fun x => integral f c (g x)) hab (fun x h1 h2 => continuousAt_of_deriv (hd x h1 h2))
    (fun x h1 h2 => hd x (le_of_lt h1) (le_of_lt h2)) hcont
```

微積分基本定理第二部分，反導數取 `x ↦ ∫_c^{g(x)} f`，結論正是 `F(g b) − F(g a)`。

### 定理：`Minilib.Trig.integral_arctan_one`

- **Lean 敘述**：

```lean
theorem integral_arctan_one : integral atanD 0 1 = qpi := by
```

- **白話翻譯**：`∫₀¹ 1/(1 + t²) dt = π/4`。
- **證明思路**：
  1. 在 `[0, π/4]` 上，`cos x > 0`、`sin x ≥ 0`，所以 `tan x ≥ 0 > −1`。
  2. 套 `integral_subst_local`，`f = atanD`、`g = tan`、`g' = 1/cos²`、`c = −1`：
     `∫₀^{π/4} atanD(tan x)·(1/cos² x) dx = ∫_{−1}^{tan(π/4)} atanD − ∫_{−1}^{tan 0} atanD`。
  3. 左邊被積函數恆等於 `1`（`atanD_tan`），所以左邊 `= π/4`。
  4. 右邊 `tan(π/4) = 1`、`tan 0 = 0`，再用區間可加性 `∫_{−1}^1 = ∫_{−1}^0 + ∫_0^1`，得右邊 `= ∫₀¹ atanD`。

  為什麼選 `c = −1`？因為 `integral_subst_local` 要求 `g(x) > c` **嚴格成立**，而 `tan 0 = 0`，所以 `c` 必須比 0 小。
- **Lean 證明逐段解說**：

```lean
  have hq := le_of_lt qpi_pos
  have hcos : ∀ x, 0 ≤ x → x ≤ qpi → 0 < cos x := fun x h0 h1 =>
    cos_pos_of_lt_halfPi h0 (lt_of_le_of_lt h1 qpi_lt)
  have hsin : ∀ x, 0 ≤ x → x ≤ qpi → 0 ≤ sin x := fun x h0 h1 =>
    sin_nonneg_of_le_pi h0 (by have := qpi_lt; have := halfPi_pos; unfold pi; grind)
```

第 1 步：在 `[0, π/4]` 上 `cos > 0`（因為 `π/4 < π/2`）、`sin ≥ 0`（因為 `π/4 ≤ π`，第 66 章的 `sin_nonneg_of_le_pi`）。

```lean
  have hsub := integral_subst_local (f := atanD) (g := tanR) (g' := fun x => inv (cos x) * inv (cos x)) (c := -1)
    atanD_cont hq (fun x h0 h1 => deriv_tan (fun e => (hcos x h0 h1).2 e.symm))
    (fun x h0 h1 => by
      -- …（省略：tan x ≥ 0，所以 −1 < tan x）
      grind)
    -- …（省略：被積函數連續性）
```

第 2 步：套局部變數變換。`deriv_tan` 需要 `cos x ≠ 0`，由 `cos x > 0` 得到（`(hcos …).2` 取出 `0 ≠ cos x`，`e.symm` 翻轉方向後產生矛盾）。

```lean
  rw [integral_congr hq (g := fun _ => (1 : Real)) (fun x h0 h1 => atanD_tan (fun e => (hcos x h0 h1).2 e.symm)),
    integral_const, tan_qpi, tan_zero,
    integral_add_interval (show (-1 : Real) ≤ 0 by grind) (show (0 : Real) ≤ 1 by grind) (fun x _ _ => atanD_cont x)] at hsub
  grind
```

第 3、4 步：在 `hsub` 裡一連串改寫：
  - `integral_congr`（第 133 章）：在 `[0, π/4]` 上被積函數等於常數 `1`（`atanD_tan`：`1/(1+tan²x) · 1/cos²x = 1`）；
  - `integral_const`：`∫ 1 = 1·(qpi − 0)`；
  - `tan_qpi`、`tan_zero`：把上下限換成 `1`、`0`；
  - `integral_add_interval`：`∫_{−1}^1 = ∫_{−1}^0 + ∫_0^1`。
  最後 `hsub` 變成 `1·(qpi − 0) = (∫_{−1}^0 + ∫_0^1) − ∫_{−1}^0`，由 `grind` 推出目標。

### 定理：`Minilib.Trig.leibniz_error`

- **Lean 敘述**：

```lean
theorem leibniz_error (n : Nat) :
    abs (qpi - partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n) ≤ inv (natCast (n + n) + 1) := by
```

- **白話翻譯**：對每個自然數 `n`，`|π/4 − Σ_{k<n} (−1)ᵏ/(2k+1)| ≤ 1/(2n+1)`。
- **證明思路**：見「數學背景」的幾何級數拆解。
- **Lean 證明逐段解說**：

```lean
  have split : ∀ t, atanD t = partialSum (fun k => npow (-(t * t)) k) n + npow (-(t * t)) n * atanD t := fun t => by
    have g := partialSum_geom (-(t * t)) n
    -- …（省略：用 calc 從幾何級數公式推出）
```

第 1 步：幾何級數拆解 `1/(1+t²) = Σ_{k<n} (−t²)ᵏ + (−t²)ⁿ·1/(1+t²)`。`partialSum_geom`（第 18 章）是 `(Σ_{k<n} rᵏ)·(1 − r) = 1 − rⁿ`；把 `r = −t²` 代入，`1 − (−t²) = 1 + t²`，再兩邊乘 `(1+t²)⁻¹` 整理（用 `calc` 三步完成）。

```lean
  have hI := integral_congr h01 (f := atanD)
    (g := fun t => partialSum (fun k => npow (-(t * t)) k) n + npow (-(t * t)) n * atanD t) (fun t _ _ => split t)
  rw [integral_arctan_one, integral_add h01 (fun x _ _ => cs x) (fun x _ _ => cr x), integral_partialSum] at hI
```

第 2 步：兩邊積分。`hI` 起初是 `∫₀¹ atanD = ∫₀¹ (部分和 + 餘項)`；改寫後左邊變 `qpi`（`integral_arctan_one`），右邊用積分線性（`integral_add`）拆開，部分和的積分用 `integral_partialSum` 換成 Leibniz 部分和。於是 `hI : qpi = Leibniz 部分和 + ∫₀¹ 餘項`。

```lean
  rw [hI, show partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n
      + integral (fun t => npow (-(t * t)) n * atanD t) 0 1 - partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n
      = integral (fun t => npow (-(t * t)) n * atanD t) 0 1 by grind]
```

把目標中的 `qpi` 換掉，`(部分和 + ∫餘項) − 部分和 = ∫餘項`，於是目標變成 `|∫₀¹ 餘項| ≤ 1/(2n+1)`。

```lean
  have hb : ∀ t, 0 ≤ t → t ≤ 1 → abs (npow (-(t * t)) n * atanD t) ≤ npow t (n + n) := fun t _ _ => by
    rw [npow_neg_sq, LinearOrderedField.abs_mul, LinearOrderedField.abs_mul, abs_npow_neg_one,
      abs_of_nonneg (npow_even_nonneg t n), abs_of_nonneg (atanD_nonneg t)]
    have := mul_le_mul_right (atanD_le_one t) (npow_even_nonneg t n); grind
```

第 3 步：逐點估計餘項。`(−t²)ⁿ = (−1)ⁿ·t²ⁿ`（`npow_neg_sq`），取絕對值：`|(−1)ⁿ| = 1`、`t²ⁿ ≥ 0`、`atanD t ≥ 0`；再因為 `atanD t ≤ 1`，得 `|餘項| ≤ t²ⁿ`。

```lean
  have := le_trans _ _ _ (abs_integral_le h01 (fun x _ _ => cr x))
    (integral_mono h01 (continuousOn_abs (fun x _ _ => cr x)) (fun x _ _ => cont_npow _ x) hb)
  rw [integral_npow h01, npow_one_real, npow_zero_succ] at this
  grind
```

第 4 步：`|∫ 餘項| ≤ ∫ |餘項|`（`abs_integral_le`，第 59 章）`≤ ∫₀¹ t²ⁿ dt`（積分保序 `integral_mono`）。`integral_npow`（第 131 章）算出 `∫₀¹ t²ⁿ = (1^{2n+1} − 0^{2n+1})/(2n+1) = 1/(2n+1)`，`grind` 收尾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `two_inv` | `1/2 + 1/2 = 1` | `mul_inv_cancel` 後 `grind` |
| `qpi_pos`、`qpi_add`、`qpi_lt` | `π/4 > 0`、`π/4 + π/4 = π/2`、`π/4 < π/2` | 展開 `qpi` 用分配律；`qpi_lt` 由前兩者 `grind` |
| `cos_qpi_pos` | `cos(π/4) > 0` | `cos_pos_of_lt_halfPi` |
| `sin_qpi` | `sin(π/4) = cos(π/4)` | `cos(π/2) = cos²(π/4) − sin²(π/4) = 0`，因式分解 `(sin − cos)(sin + cos) = 0`，而 `sin + cos > 0` |
| `tan_qpi`、`tan_zero` | `tan(π/4) = 1`、`tan 0 = 0` | 由 `sin_qpi`、`sin 0 = 0` |
| `deriv_tan` | `cos x ≠ 0` ⇒ `(tan x)' = 1/cos² x` | 商法則 `deriv_div`，再用 `sin² + cos² = 1` |
| `one_add_sq_pos` | `1 + u² > 0` | `sq_nonneg` |
| `atanD_cont` | `1/(1+u²)` 處處連續 | 可微 ⇒ 連續（`deriv_inv`） |
| `atanD_le_one`、`atanD_nonneg` | `0 ≤ 1/(1+u²) ≤ 1` | 由 `1 ≤ 1 + u²` 與倒數為正 |
| `atanD_tan` | `1/(1 + tan² x) · 1/cos² x = 1` | 先證 `(1 + tan²x)·cos²x = 1`，再用 `calc` 推出 `1/(1+tan²x) = cos²x` |
| `npow_neg_sq` | `(−t²)ᵏ = (−1)ᵏ·t²ᵏ` | 對 `k` 遞迴 |
| `npow_one_real`、`npow_zero_succ` | `1ⁿ = 1`、`0ⁿ⁺¹ = 0` | 遞迴／直接展開 |
| `cont_npow`、`cont_neg_sq_pow`、`cont_partialSum` | `tⁿ`、`(−t²)ᵏ`、`Σ_{k<m}(−t²)ᵏ` 都連續 | 可微 ⇒ 連續；合成；對 `m` 歸納 |
| `integral_neg_sq_pow` | `∫₀¹ (−t²)ᵏ dt = (−1)ᵏ/(2k+1)` | `npow_neg_sq` 抽出常數，再用 `integral_npow` |
| `integral_partialSum` | 有限和的積分 = 積分的有限和 | 對 `n` 歸納，用 `integral_add` 與 `integral_neg_sq_pow` |
| `abs_npow_neg_one` | `|(−1)ⁿ| = 1` | 對 `n` 遞迴 |
| `npow_add_real`、`npow_even_nonneg` | `t^{m+k} = tᵐ·tᵏ`；`t^{n+n} ≥ 0` | 遞迴；寫成平方 |
| **`leibniz`** | **`Σ (−1)ᵏ/(2k+1)` 收斂到 `π/4`** | 由 `leibniz_error`：對 `ε`，用阿基米德性質取 `N > 1/ε`，則 `n ≥ N` 時 `1/(2n+1) < ε` |

`leibniz` 的證明值得多說幾句：

```lean
theorem leibniz : SeqTendsTo (fun n => partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n) qpi := by
  intro ε hε
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, fun n hn => ?_⟩
  -- …（省略）
```

`archimedean`（阿基米德性質，第 12 章 `Real`）：對任何實數 `x`，存在自然數 `N > x`。取 `N > 1/ε`；當 `n ≥ N`，`2n + 1 > N > 1/ε`，所以 `1/(2n+1) < ε`。程式中後半段用 `le_total` 分「`ε ≤ 1/(2n+1)`」與「`1/(2n+1) ≤ ε`」兩種情況：前者會推出 `ε(2n+1) ≤ 1`，與 `ε(2n+1) > 1` 矛盾（`exfalso`）；後者再用 `em`（排中律）排除相等的情況，得到嚴格不等式。

## 本章值得注意的 Lean 寫法

- **`calc`**：串接等式鏈的寫法（`atanD_tan`、`leibniz_error` 的 `split`）：

  ```lean
  calc inv (1 + tanR x * tanR x) = … := by …
    _ = … := by grind
    _ = cos x * cos x := by rw [i2, one_mul]
  ```
  每一行的 `_` 代表上一行的右邊，每一步各自給證明。這和紙筆推導「A = B = C = D」完全對應。
- **`(hcos x h0 h1).2 e.symm`**：`0 < cos x` 在本庫是 `0 ≤ cos x ∧ 0 ≠ cos x`，`.2` 取出 `0 ≠ cos x`，它是一個「從 `0 = cos x` 推出矛盾」的函式；`e : cos x = 0` 用 `e.symm` 翻成 `0 = cos x` 餵進去。整個 `fun e => …` 就證明了 `cos x ≠ 0`。
- **`rw [...] at hsub`**：在假設（而非目標）裡改寫。本章常把一個大等式先建立在假設中，再一連串改寫整理。
- **`exfalso`**：把目標換成 `False`，表示「這個情況不可能，我要推出矛盾」。
- **`rcases em P with e | e`**：`em` 是排中律（`P ∨ ¬P`），用來分「相等／不相等」兩種情況。
- **`show … from funext fun t => …`**：在 `integral_neg_sq_pow` 中，先證兩個函數相等（`funext`），再用它改寫積分裡的被積函數。

## 小結

本章用「積分 + 幾何級數」的經典方法證明了 Leibniz 級數 `π/4 = Σ (−1)ᵏ/(2k+1)`，並給出誤差界 `1/(2n+1)`。值得注意的技巧是 `integral_subst_local`：在沒有 arctan 的情況下，直接用 `∫_c^y f` 當反導數做變數變換。本章同時建立了 `tanR`、`qpi` 與 `(tan x)' = 1/cos² x`。目前沒有其他模組 import 本章，它是這條「積分應用」路線上的一個成果展示。
