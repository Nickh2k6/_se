# 第 131 章　IntegralMVT：積分均值定理與冪函數的積分

> 原始檔：`Minilib/IntegralMVT.lean`（約 61 行）　依賴：`FTC`（第 72 章）　新增公理：無

## 本章重點

這是一個很短但很實用的章節，證明了兩件事：

1. **積分均值定理**（`integral_mvt`）：`f` 在 `[a, b]` 上連續且 `a < b`，則存在某個 `c ∈ [a, b]` 使 `∫ₐᵇ f = f(c)·(b − a)`。
2. **冪函數的積分**（`integral_npow`）：`∫ₐᵇ xⁿ dx = (bⁿ⁺¹ − aⁿ⁺¹)/(n + 1)`。

第一個定理把「極值定理」和「中間值定理」組合起來；第二個則是微積分基本定理的直接應用。後面的第 134 章（`Leibniz`，Leibniz 級數）和第 144 章（`Basel`）會 import 本章，實際用到的是 `integral_npow`（例如 Leibniz 級數要算 `∫₀¹ t²ᵏ dt`）。

## 數學背景

### 積分均值定理在說什麼？

把 `∫ₐᵇ f` 想成「曲線下面積」。積分均值定理說：一定可以找到一個高度 `f(c)`，使得「寬 `b − a`、高 `f(c)` 的長方形」面積剛好等於曲線下面積。換句話說，`f` 在 `[a, b]` 上的**平均值** `(1/(b−a))·∫ₐᵇ f` 一定會被 `f` 在某點 `c` 真的取到。

例：`f(x) = x` 在 `[0, 2]`，`∫₀² x dx = 2`，平均值 `2/2 = 1`，取 `c = 1` 就有 `f(1)·2 = 2`。

### 紙筆證明

1. **極值定理**（extreme value theorem，閉區間上的連續函數一定取得最大值與最小值）：存在 `x₁, x₂ ∈ [a,b]`，使 `m = f(x₁)` 是最小值、`M = f(x₂)` 是最大值。
2. 因為 `m ≤ f ≤ M`，積分保序給出 `m(b − a) ≤ ∫ₐᵇ f ≤ M(b − a)`。
3. 令 `y = (∫ₐᵇ f)/(b − a)`（平均值），兩邊除以 `b − a > 0`，得到 `m ≤ y ≤ M`。
4. **中間值定理**（intermediate value theorem，連續函數在兩點之間會取遍兩端值之間的所有值）：在 `x₁` 與 `x₂` 之間有 `c` 使 `f(c) = y`。
5. 所以 `∫ₐᵇ f = y·(b − a) = f(c)·(b − a)`。

第 4 步有個小細節：`x₁` 不一定在 `x₂` 左邊。若 `x₁ ≤ x₂`，直接在 `[x₁, x₂]` 上用中間值定理；若 `x₂ ≤ x₁`，就在 `[x₂, x₁]` 上對 `−f` 用中間值定理（因為本庫的 `IVT` 要求左端點值 ≤ 目標 ≤ 右端點值）。

### 冪函數的積分

`(xⁿ⁺¹/(n+1))' = xⁿ`，所以由微積分基本定理，`∫ₐᵇ xⁿ = bⁿ⁺¹/(n+1) − aⁿ⁺¹/(n+1)`。

## 定義與符號

本章沒有新定義。用到的既有概念：

- `integral f a b`：`∫ₐᵇ f`（第 57 章）。
- `npow x n`：`xⁿ`，第 3 章（`Algebra`）以遞迴定義：`npow a 0 = 1`、`npow a (n+1) = npow a n * a`。
- `Field.inv x`：`x` 的倒數 `1/x`；`natCast n`：把自然數 `n` 轉成實數。
- `a < b`：在本庫中定義為 `a ≤ b ∧ a ≠ b`（第 4 章 `Order`），所以 `h.left : a ≤ b`、`h.right : a ≠ b`。
- `EVT`、`EVT_min`、`IVT`：第 14 章（`RealAnalysis`）的極值定理（最大／最小）與中間值定理：

```lean
theorem EVT {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x := by

theorem IVT {f : Real → Real} {a b c : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hfa : f a ≤ c) (hfc : c ≤ f b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f x = c := by
```

- `integral_bounds`（第 57 章）：`[a,b]` 上 `m ≤ f ≤ M` ⇒ `m(b − a) ≤ ∫ f ≤ M(b − a)`。

## 招牌定理精講

### 定理：`Minilib.FTC.integral_mvt`

- **Lean 敘述**：

```lean
theorem integral_mvt {f : Real → Real} {a b : Real} (hab : a < b) (hf : ContinuousOn f a b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ integral f a b = f c * (b - a) := by
```

- **白話翻譯**：`f` 是實函數，`a < b`（`hab`），`f` 在閉區間 `[a, b]` 上連續（`hf`）。結論：存在 `c` 滿足 `a ≤ c ≤ b`，且 `∫ₐᵇ f = f(c)·(b − a)`。
- **證明思路**：見上方「紙筆證明」五步。
- **Lean 證明逐段解說**：

```lean
  obtain ⟨x2, h21, h22, hmax⟩ := EVT (le_of_lt hab) hf
  obtain ⟨x1, h11, h12, hmin⟩ := EVT_min (le_of_lt hab) hf
  obtain ⟨h1, h2⟩ := integral_bounds (le_of_lt hab) hf hmin hmax
```

第 1、2 步。`obtain ⟨x2, h21, h22, hmax⟩ := …` 把「存在 `x` 使得 A ∧ B ∧ C」拆開，取出見證 `x2` 和三個性質（`a ≤ x2`、`x2 ≤ b`、`f x2` 是最大值）。`x1` 同理是最小值點。然後 `integral_bounds` 給出 `h1 : f x1 * (b - a) ≤ ∫ f`、`h2 : ∫ f ≤ f x2 * (b - a)`。

```lean
  have hba : 0 < b - a := sub_pos hab
  have hk := Field.mul_inv_cancel _ (Ne.symm hba.right)
  obtain ⟨y, hy⟩ : ∃ y, y = integral f a b * Field.inv (b - a) := ⟨_, rfl⟩
  have hyI : y * (b - a) = integral f a b := by rw [hy]; grind
```

第 3 步的準備：
- `hba`：`b − a > 0`。
- `hk`：`(b − a)·(b − a)⁻¹ = 1`。`Field.mul_inv_cancel` 需要「`b − a ≠ 0`」，而 `hba.right` 是 `0 ≠ b - a`（因為 `<` 定義成 `≤ ∧ ≠`），用 `Ne.symm` 把等式方向翻過來。
- `obtain ⟨y, hy⟩ : ∃ y, y = … := ⟨_, rfl⟩`：這是一個小技巧，**給一個長式子取名字** `y`，並記住 `hy : y = ∫ f · (b − a)⁻¹`。這樣後面 `grind` 處理的是一個變數 `y`，不用每次面對整個積分式子。
- `hyI`：`y·(b − a) = ∫ f`，把 `hy` 代入後由 `grind`（配合 `hk`）完成。

```lean
  have hmy : f x1 ≤ y := le_of_not_lt fun hlt => by
    have := mul_lt_mul_right hlt hba; grind
  have hyM : y ≤ f x2 := le_of_not_lt fun hlt => by
    have := mul_lt_mul_right hlt hba; grind
```

第 3 步：證明 `m ≤ y ≤ M`。用反證法：`le_of_not_lt` 把「`f x1 ≤ y`」化成「`y < f x1` 不成立」。假設 `hlt : y < f x1`，兩邊乘上正數 `b − a`（`mul_lt_mul_right`）得到 `y(b−a) < f(x1)(b−a)`，即 `∫ f < m(b − a)`，與 `h1` 矛盾，`grind` 找出矛盾。另一邊同理。

```lean
  rcases le_total x1 x2 with h | h
  · obtain ⟨c, hc1, hc2, hc⟩ := IVT h (continuousOn_sub hf h11 h22) hmy hyM
    exact ⟨c, by grind, by grind, by rw [hc, hyI]⟩
```

第 4 步，情況一 `x1 ≤ x2`：`le_total` 給出「`x1 ≤ x2` 或 `x2 ≤ x1`」，`rcases … with h | h` 分兩種情況。在 `[x1, x2]` 上用 `IVT`（`continuousOn_sub` 把 `[a,b]` 上的連續限制到子區間 `[x1, x2]`），得到 `c` 與 `hc : f c = y`。最後三個結論：`a ≤ c`、`c ≤ b` 由 `grind` 從 `a ≤ x1 ≤ c ≤ x2 ≤ b` 推出；積分等式 `∫ f = f c * (b - a)` 用 `hc` 把 `f c` 換成 `y`，再用 `hyI` 換成 `∫ f`。

```lean
  · obtain ⟨c, hc1, hc2, hc⟩ := IVT (f := fun x => -f x) (c := -y) h
      (fun x h1 h2 => continuousAt_neg (continuousOn_sub hf h21 h12 x h1 h2))
      (by show -f x2 ≤ -y; grind) (by show -y ≤ -f x1; grind)
    exact ⟨c, by grind, by grind, by
      have : f c = y := by have : -f c = -y := hc; grind
      rw [this, hyI]⟩
```

情況二 `x2 ≤ x1`：在 `[x2, x1]` 上，左端 `f x2 = M` 比較大，不符合 `IVT` 要求的「左小右大」。解法是對 `−f` 用 `IVT`、目標值 `−y`：`−f(x2) = −M ≤ −y ≤ −m = −f(x1)`。`continuousAt_neg` 說連續函數取負號仍連續。得到 `−f(c) = −y` 後，用 `grind` 推出 `f c = y`，最後同情況一。

### 定理：`Minilib.FTC.integral_npow`

- **Lean 敘述**：

```lean
theorem integral_npow {a b : Real} (hab : a ≤ b) (n : Nat) :
    integral (fun x => npow x n) a b = (npow b (n + 1) - npow a (n + 1)) * Field.inv (natCast n + 1) := by
```

- **白話翻譯**：`a ≤ b`，`n` 是自然數。結論：`∫ₐᵇ xⁿ dx = (bⁿ⁺¹ − aⁿ⁺¹)·(n+1)⁻¹`。
- **證明思路**：`F(x) = xⁿ⁺¹·(n+1)⁻¹` 的導數是 `xⁿ`；套微積分基本定理 `ftc2` 得 `F(b) − F(a)`，再整理成目標形式。
- **Lean 證明逐段解說**：

```lean
  have hk := Field.mul_inv_cancel _ (Ne.symm (Series.natCast_succ_pos n).right)
```

`hk : (n + 1)·(n + 1)⁻¹ = 1`。`natCast_succ_pos n` 說 `0 < n + 1`，同樣用 `.right` 取出 `0 ≠ n+1`，再翻向。

```lean
  have hd : ∀ t, HasDerivAt (fun x => npow x (n + 1) * Field.inv (natCast n + 1)) t (npow t n) := fun t =>
    deriv_eq_of (deriv_mul (deriv_npow (n + 1) t) (deriv_const _ t)) (by
      show (natCast n + 1) * npow t n * Field.inv (natCast n + 1) + npow t (n + 1) * 0 = npow t n
      grind)
```

算反導數的導數。`deriv_npow (n + 1) t` 說 `(xⁿ⁺¹)' = (n+1)·xⁿ`（第 14 章；原式是 `natCast (n+1) * npow t ((n+1) - 1)`，`show` 那行把它寫成定義上相等的 `(natCast n + 1) * npow t n`）；常數 `(n+1)⁻¹` 的導數是 `0`（`deriv_const`）；乘法法則 `deriv_mul` 合起來得到

`(n+1)·tⁿ·(n+1)⁻¹ + tⁿ⁺¹·0`，

再用 `grind`（配合 `hk`）化簡成 `tⁿ`。

```lean
  rw [ftc2 hab (fun t _ _ => continuousAt_of_deriv (hd t)) (fun t _ _ => hd t)
    (fun t _ _ => continuousAt_of_deriv (deriv_npow n t))]
  grind
```

套 `ftc2`：反導數連續（因為可微）、導數正確（`hd`）、被積函數 `xⁿ` 連續（因為它也可微）。改寫後目標是 `bⁿ⁺¹(n+1)⁻¹ − aⁿ⁺¹(n+1)⁻¹ = (bⁿ⁺¹ − aⁿ⁺¹)(n+1)⁻¹`，分配律由 `grind` 處理。

## 其他定理一覽

本章只有上面兩個定理，沒有其他輔助引理。

## 本章值得注意的 Lean 寫法

- **`obtain ⟨y, hy⟩ : ∃ y, y = 長式子 := ⟨_, rfl⟩`**：替長式子取名字的慣用法。`⟨_, rfl⟩` 證明「存在 `y` 等於它」（見證就是它自己），`obtain` 再把它拆成一個新變數 `y` 和等式 `hy`。這樣 `grind` 這類自動化工具面對的是簡單的變數。
- **`le_of_not_lt fun hlt => …`**：反證法寫法。要證 `x ≤ y`，改證「假設 `y < x`（叫 `hlt`）會導出矛盾」。
- **`rcases le_total x1 x2 with h | h`**：分情況討論。`le_total` 給出 `x1 ≤ x2 ∨ x2 ≤ x1`，`|` 代表「或」的兩個分支，各自叫 `h`。接下來的兩個 `·`（中黑點）分別處理兩個分支。
- **`(f := fun x => -f x) (c := -y)`**：具名引數，明確告訴 `IVT` 這次的函數是 `−f`、目標值是 `−y`。
- **`hba.right`、`Ne.symm`**：因為 `<` 是 `≤ ∧ ≠` 的組合，`.right` 取出 `≠` 的部分；`Ne.symm` 把 `0 ≠ x` 翻成 `x ≠ 0`。
- **`show … ; grind`**：先用 `show` 把目標寫成定義上相等、但更好讀的形式（例如 `-f x2 ≤ -y` 而不是 `(fun x => -f x) x2 ≤ -y`），再讓 `grind` 做線性推理。

## 小結

本章用「極值定理 → 積分估計 → 中間值定理」證明了積分均值定理，並用微積分基本定理算出 `∫ₐᵇ xⁿ`。第 134 章（`Leibniz`）與第 144 章（`Basel`）會用 `integral_npow` 計算多項式的積分；`integral_mvt` 本身則是一個可供日後使用的基本工具。
