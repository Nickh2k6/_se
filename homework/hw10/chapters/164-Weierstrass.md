# 第 164 章　Weierstrass：用 Bernstein 多項式證明 Weierstrass 逼近定理

> 原始檔：`Minilib/Weierstrass.lean`（約 134 行）　依賴：`DiscreteProb`（第 162 章）、`IntegralAbs`（第 59 章）　新增公理：無（間接用到第 12 章 `Real` 的完備性公理）

## 本章重點

這一章證明了分析學的經典定理——**Weierstrass 逼近定理**：閉區間 `[0, 1]` 上的任何連續函數 `f`，都可以被多項式「一致地」逼近到任意精確。也就是說，給定任何誤差 `ε > 0`，都找得到一個多項式，使它在整個 `[0, 1]` 上與 `f` 的差距都小於 `ε`。

本庫採用的是 1912 年 Bernstein 的**機率論證**：把逼近多項式寫成「二項分布下 `f(k/n)` 的期望值」，再用第 162 章算好的**二項分布變異數**控制誤差。所以這章是一個很漂亮的例子——**機率工具被拿來證明一個純分析的定理**。招牌定理是 `weierstrass`，關鍵引理是 `bern_var`（`Σ (k/n − x)²·pₖ = x(1 − x)/n`）。

## 數學背景

### 一致逼近是什麼意思？

「多項式 `Pₙ` 一致逼近 `f`」的意思是：

`對任意 ε > 0，存在 n，使得對所有 x ∈ [0, 1]，|Pₙ(x) − f(x)| < ε`。

重點在「**同一個 n 對所有 x 都有效**」（這就是「一致」，uniform 的意思）。如果只要求「每個 x 各自找得到 n」，那叫逐點逼近，比較弱。

### Bernstein 多項式

給定 `f` 與正整數 `n`，**Bernstein 多項式**定義為

`Bₙf(x) = Σ_{k=0}^{n} f(k/n) · C(n, k) · xᵏ · (1 − x)ⁿ⁻ᵏ`。

用機率的眼光看：令 `X ~ B(n, x)`（丟 n 次正面機率為 x 的銅板，X 是正面次數），則 `pₖ = C(n,k) xᵏ (1−x)ⁿ⁻ᵏ` 正是 `P(X = k)`，於是

`Bₙf(x) = E[ f(X/n) ]`。

直覺：由弱大數法則（第 162 章），`X/n` 大多數時候都很接近 `x`；而 `f` 連續，所以 `f(X/n)` 大多數時候也很接近 `f(x)`，平均起來 `Bₙf(x) ≈ f(x)`。

### 紙筆證明

設 `|f| ≤ M`（閉區間上連續函數有界），且 `f` 在 `[0, 1]` 上**一致連續**（uniformly continuous：對每個 `ε'` 有一個**不依賴位置**的 `δ`，只要 `|y − x| < δ` 就有 `|f(y) − f(x)| < ε'`；這是 Heine–Cantor 定理保證的）。

1. 因為 `Σ pₖ = 1`，`Bₙf(x) − f(x) = Σ (f(k/n) − f(x))·pₖ`，所以
   `|Bₙf(x) − f(x)| ≤ Σ |f(k/n) − f(x)|·pₖ`。
2. 對每一項分兩種情況：
   - 若 `|k/n − x| < δ`：`|f(k/n) − f(x)| < ε/2`。
   - 若 `|k/n − x| ≥ δ`：`|f(k/n) − f(x)| ≤ 2M`，而此時 `(k/n − x)²/δ² ≥ 1`，所以 `≤ 2M·(k/n − x)²/δ²`。
   兩種情況合起來：**永遠有** `|f(k/n) − f(x)| ≤ ε/2 + (2M/δ²)·(k/n − x)²`。
3. 加總：`Σ |…|·pₖ ≤ ε/2 · Σ pₖ + (2M/δ²) · Σ (k/n − x)² pₖ = ε/2 + (2M/δ²) · x(1−x)/n`。
4. 因為 `x(1 − x) ≤ 1`，取 n 夠大使 `2M/(δ² n) < ε/2`，就得到 `|Bₙf(x) − f(x)| < ε`。這個 n 只依賴 `M`、`δ`、`ε`，**與 x 無關**，所以是一致逼近。

第 3 步裡的 `Σ (k/n − x)² pₖ = x(1−x)/n` 就是 `Var(X/n) = Var(X)/n² = nx(1−x)/n²`，由第 162 章的 `binom_var` 換算而來。

## 定義與符號

本章唯一的新定義是 Bernstein 多項式：

```lean
noncomputable def bernstein (f : Real → Real) (n : Nat) (x : Real) : Real :=
  sumRange (fun k => f (natCast k * inv (natCast n)) * binomPmf n x k) (n + 1)
```

- `f : Real → Real`：要被逼近的函式。
- `n : Nat`：多項式的次數。
- `x : Real`：自變數。
- `natCast k * inv (natCast n)` 就是 `k / n`（`inv` 是倒數）。
- `binomPmf n x k` 是第 162 章的二項機率 `C(n, k)·xᵏ·(1 − x)ⁿ⁻ᵏ`——注意這裡把「機率 p」的位置換成了自變數 `x`。
- `sumRange g (n + 1)` 是 `g 0 + g 1 + ⋯ + g n`。

另外沿用的概念（都不是本章定義）：
- `ContinuousOn f a b`（第 13 章 `Limits`）：`f` 在 `[a, b]` 的每一點都連續。
- `UniformContinuousOn f a b`（第 14 章 `RealAnalysis`）：

```lean
def UniformContinuousOn (f : Real → Real) (a b : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
    abs (x - y) < δ → abs (f x - f y) < ε
```

## 招牌定理精講

### 定理：`Minilib.Stats.bern_var`

- **Lean 敘述**：

```lean
theorem bern_var (n : Nat) (hn : 0 < (natCast n : Real)) (x : Real) :
    sumRange (fun k => (natCast k * inv (natCast n) - x) * (natCast k * inv (natCast n) - x) * binomPmf n x k) (n + 1)
      = x * (1 - x) * inv (natCast n) := by
```

- **白話翻譯**：
  - `n` 是正整數（`hn` 說它轉成實數後大於 0，這樣才能除以 n）。
  - `x` 是任意實數（這是代數恆等式，不需要 `0 ≤ x ≤ 1`）。
  - 左邊是 `Σ_{k=0}^{n} (k/n − x)² · pₖ`，也就是「比例 `X/n` 的變異數」。
  - 結論：它等於 `x(1 − x)/n`。

- **證明思路**：`k/n − x = (k − nx)/n`，所以 `(k/n − x)² pₖ = (1/n²)·(k − nx)² pₖ`。把 `1/n²` 提出總和外，剩下的正是 `binom_var` 給的 `nx(1 − x)`，最後 `nx(1−x)/n² = x(1−x)/n`。

- **Lean 證明逐段解說**：

```lean
  have i1 := mul_inv_cancel (natCast n : Real) (fun e => hn.2 e.symm)
```

先備好 `n · (1/n) = 1`。`hn : 0 < n` 在本庫的定義是「`0 ≤ n` 且 `0 ≠ n`」的組合，所以 `hn.2` 取出「`0 ≠ n`」，再用 `e.symm` 翻轉方向得到 `n ≠ 0` 的證明。

```lean
  have e : ∀ k, (natCast k * inv (natCast n) - x) * (natCast k * inv (natCast n) - x) * binomPmf n x k
      = (inv (natCast n) * inv (natCast n)) * ((natCast k - natCast n * x) * (natCast k - natCast n * x) * binomPmf n x k) :=
    fun k => by
      have : natCast k * inv (natCast n) - x = (natCast k - natCast n * x) * inv (natCast n) := by
        rw [show (natCast k - natCast n * x) * inv (natCast n) = natCast k * inv (natCast n) - x * (natCast n * inv (natCast n)) by grind,
          i1, mul_one]
      rw [this]; grind
```

逐項恆等式。內層 `have` 證明 `k/n − x = (k − nx)/n`：先用 `grind` 把右邊展開成 `k/n − x·(n·(1/n))`，再用 `i1` 把 `n·(1/n)` 換成 1。`grind` 本身不知道 `n · inv n = 1`（那需要 `n ≠ 0`），所以要手動補這一步。

```lean
  rw [sumRange_congr (fun k _ => e k), ← mul_sumRange, binom_var]
  rw [show inv (natCast n) * inv (natCast n) * (natCast n * x * (1 - x)) = x * (1 - x) * inv (natCast n) * (natCast n * inv (natCast n)) by grind,
    i1, mul_one]
```

用 `e` 改寫每一項、把常數 `1/n²` 提出（`← mul_sumRange`）、代入 `binom_var` 得到 `(1/n²)·(n x (1 − x))`。最後一樣的技巧：用 `grind` 重排成 `x(1−x)/n · (n·(1/n))`，再用 `i1` 消掉。

### 定理：`Minilib.Stats.weierstrass`

- **Lean 敘述**：

```lean
theorem weierstrass {f : Real → Real} (hf : ContinuousOn f 0 1) {ε : Real} (hε : 0 < ε) :
    ∃ n : Nat, ∀ x, 0 ≤ x → x ≤ 1 → abs (bernstein f n x - f x) < ε := by
```

- **白話翻譯**：
  - `f` 在 `[0, 1]` 上連續（`hf`）。
  - `ε` 是任意正數（允許的誤差）。
  - 結論：存在次數 `n`，使得**對所有** `x ∈ [0, 1]`，`|Bₙf(x) − f(x)| < ε`。由於 `bernstein f n` 是多項式，這就是 Weierstrass 逼近定理。

- **證明思路**：照「數學背景」的四步走，其中 `ε/2` 在程式裡叫 `e2`。

- **Lean 證明逐段解說**：

**第一段：準備常數 M、e2、δ、n。**

```lean
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  obtain ⟨M, hM⟩ := continuousOn_bddAbove h01 (continuousOn_abs hf)
  have hM0 : 0 ≤ M := le_trans _ _ _ (abs_nonneg _) (hM 0 (le_refl _) h01)
```

- `continuousOn_abs hf`（第 59 章）：`f` 連續 ⇒ `|f|` 連續。
- `continuousOn_bddAbove`（第 14 章）：閉區間上的連續函數有上界。合起來得到 `M`，使 `|f(x)| ≤ M` 對所有 `x ∈ [0,1]`。
- `hM0`：`0 ≤ |f(0)| ≤ M`，所以 `M ≥ 0`。

```lean
  obtain ⟨e2, he2, hee⟩ : ∃ e2, 0 < e2 ∧ e2 + e2 = ε := ⟨ε * inv (1 + 1), mul_pos hε (inv_pos h2), by
    have := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm); grind⟩
```

這裡的 `h2 : (0 : Real) < 1 + 1` 是前一行用 `grind` 證的。取 `e2 = ε/2`，並記下 `e2 + e2 = ε`。原始碼在這裡一律把 2 寫成 `1 + 1`（雖然第 12 章其實有提供 `2` 這種數字字面值），這樣 `grind` 處理時只需要知道 `1`。

```lean
  obtain ⟨δ, hδ, hδc⟩ := heine_cantor h01 hf e2 he2
```

**Heine–Cantor 定理**（第 14 章）：閉區間上連續 ⇒ 一致連續。對 `e2` 取出對應的 `δ`。

```lean
  -- 取 `n` 使 `2M/(nδ²) < ε/2`
  obtain ⟨n, hn⟩ := archimedean ((1 + 1) * M * inv (δ * δ) * inv e2)
```

**阿基米德性質**（第 12 章）：對任何實數都有更大的自然數。這裡取 `n > 2M/(δ² e2)`。後面幾行證明 `n > 0`（`hn0`）並準備 `n·(1/n) = 1`（`in1`）、`e2·(1/e2) = 1`（`ie2`）。

```lean
  refine ⟨n, fun x hx0 hx1 => ?_⟩
  have hp0 : ∀ k, 0 ≤ binomPmf n x k := binomPmf_nonneg hx0 hx1 n
  have hsum := binomPmf_sum n x
```

**注意 n 在引入 x 之前就決定了**——這正是「一致」的關鍵。接著對任意 `x ∈ [0, 1]`，拿到第 162 章的「機率非負」與「機率總和為 1」。

**第二段：逐項估計（紙筆第 2 步）。**

```lean
  have pt : ∀ k, k < n + 1 → abs ((f (natCast k * inv (natCast n)) - f x) * binomPmf n x k)
      ≤ e2 * binomPmf n x k + ((1 + 1) * M * inv (δ * δ)) *
        ((natCast k * inv (natCast n) - x) * (natCast k * inv (natCast n) - x) * binomPmf n x k) := fun k hk => by
```

目標是每一項 `|f(k/n) − f(x)|·pₖ ≤ e2·pₖ + (2M/δ²)·(k/n − x)²·pₖ`。

先證 `0 ≤ k/n ≤ 1`（`hk0`、`hk1`，因為 `k ≤ n`），這樣 `k/n` 才在 `f` 的定義範圍 `[0, 1]` 內。然後：

```lean
    rw [LinearOrderedField.abs_mul, abs_of_nonneg (hp0 k)]
    obtain ⟨y, hy⟩ : ∃ y, y = natCast k * inv (natCast n) := ⟨_, rfl⟩
    rw [← hy] at hk0 hk1 ⊢
```

- `|a·b| = |a|·|b|`，而 `|pₖ| = pₖ`（非負）。
- 把 `k/n` 這個長式子取名為 `y`，讓後面的推理更乾淨（作用類似 `generalize`）。

核心不等式 `key`，分兩種情況：

```lean
    have key : abs (f y - f x) ≤ e2 + (1 + 1) * M * inv (δ * δ) * ((y - x) * (y - x)) := by
      by_cases h : abs (y - x) < δ
      · have := hδc y x hk0 hk1 hx0 hx1 h; grind
      · have h : δ ≤ abs (y - x) := le_of_not_lt h
        -- `(y − x)² ≥ δ²`
        have hsq : δ * δ ≤ (y - x) * (y - x) := by
          -- …（省略：δ·δ ≤ |y−x|·δ ≤ |y−x|·|y−x| = (y−x)²）
        have m1 := mul_le_mul_right hsq (mul_nonneg (mul_nonneg (le_of_lt h2) hM0) (le_of_lt (inv_pos hδ2)))
        have e3 : δ * δ * ((1 + 1) * M * inv (δ * δ)) = (1 + 1) * M := by
          rw [show δ * δ * ((1 + 1) * M * inv (δ * δ)) = (1 + 1) * M * (δ * δ * inv (δ * δ)) by grind, iδ, mul_one]
        have t := abs_triangle (f y) (-f x); rw [abs_neg] at t
        have := hM y hk0 hk1; have := hM x hx0 hx1
        grind
```

- **情況一**（`|y − x| < δ`）：一致連續 `hδc` 直接給出 `|f y − f x| < e2`，而第二項非負（前面的 `hq`），`grind` 收尾。
- **情況二**（`|y − x| ≥ δ`）：
  - `hsq`：`δ² ≤ (y − x)²`。
  - `m1`、`e3`：兩邊乘上 `2M/δ²`，得到 `2M ≤ (2M/δ²)·(y − x)²`。
  - `t`：三角不等式 `|f y + (−f x)| ≤ |f y| + |−f x|`，再用 `abs_neg` 把 `|−f x|` 換成 `|f x|`。
  - 加上 `|f y| ≤ M`、`|f x| ≤ M`，`grind` 串起：`|f y − f x| ≤ 2M ≤ (2M/δ²)(y−x)² ≤ e2 + (2M/δ²)(y−x)²`。

最後 `mul_le_mul_right key (hp0 k)` 兩邊乘上 `pₖ ≥ 0`，`grind` 整理成 `pt` 要的形式。

**第三段：把 `Bₙf(x) − f(x)` 寫成一個總和（紙筆第 1 步）。**

```lean
  have hB : sumRange (fun k => (f (natCast k * inv (natCast n)) - f x) * binomPmf n x k) (n + 1) = bernstein f n x - f x := by
    rw [sumRange_congr (g := fun k => f (natCast k * inv (natCast n)) * binomPmf n x k + (-f x) * binomPmf n x k)
      (fun k _ => by grind), sumRange_add, ← mul_sumRange, hsum]
    unfold bernstein; grind
  rw [← hB]
```

`Σ (f(k/n) − f(x)) pₖ = Σ f(k/n) pₖ + (−f(x))·Σ pₖ = Bₙf(x) − f(x)`，用到 `Σ pₖ = 1`（`hsum`）。

**第四段：加總並收尾（紙筆第 3、4 步）。**

```lean
  have s1 := le_trans _ _ _ (abs_sumRange_le _ _) (sumRange_le_on pt)
  rw [sumRange_add, ← mul_sumRange, ← mul_sumRange, hsum, bern_var n hn0 x] at s1
```

- `abs_sumRange_le`：`|Σ gₖ| ≤ Σ |gₖ|`（有限和的三角不等式）。
- `sumRange_le_on pt`：逐項用 `pt` 估計。
- 再把右邊拆開、代入 `Σ pₖ = 1` 和 `bern_var`，得到
  `s1 : |Bₙf(x) − f(x)| ≤ e2·1 + (2M/δ²)·(x(1−x)/n)`。

```lean
  have hx : x * (1 - x) ≤ 1 := by have := mul_le_mul_right hx1 (show 0 ≤ 1 - x by grind); grind
  have m2 := mul_le_mul_right hx (le_of_lt (inv_pos hn0))
  have m3 := mul_le_mul_right m2 (mul_nonneg (mul_nonneg (le_of_lt h2) hM0) (le_of_lt (inv_pos hδ2)))
  -- `2M/(δ² n) < e2`
  have m4 := mul_lt_mul_left hn he2
  -- …（省略：e5 把 e2 · (2M/δ² · 1/e2) 化簡成 2M/δ²）
  rw [e5] at m4
  have m5 := mul_lt_mul_right m4 (inv_pos hn0)
  rw [show e2 * natCast n * inv (natCast n) = e2 * (natCast n * inv (natCast n)) by grind, in1, mul_one] at m5
  grind
```

- `hx`、`m2`、`m3`：`x(1−x) ≤ 1`，所以 `(2M/δ²)·x(1−x)/n ≤ (2M/δ²)/n`。
- `m4`、`m5`：由 `n > 2M/(δ² e2)` 推出 `(2M/δ²)/n < e2`（先兩邊乘 `e2`，再乘 `1/n`）。
- 最後 `grind` 把 `s1`、`m3`、`m5`、`hee`（`e2 + e2 = ε`）串起來：`|Bₙf(x) − f(x)| ≤ e2 + (2M/δ²)/n < e2 + e2 = ε`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `bernstein` | Bernstein 多項式 `Bₙf(x) = Σ f(k/n)·C(n,k)xᵏ(1−x)ⁿ⁻ᵏ` | 定義（二項分布下 `f(k/n)` 的期望值） |
| `sumRange_le_on` | 只要 `k < n` 的項都滿足 `f k ≤ g k`，就有 `Σ f ≤ Σ g` | 對 n 歸納，`omega` 處理下標範圍 |
| `abs_sumRange_le` | `|Σ gₖ| ≤ Σ |gₖ|` | 對 n 歸納，每步用三角不等式 `abs_triangle` |
| `bern_var` | `Σ (k/n − x)²·pₖ = x(1 − x)/n` | 提出 `1/n²` 後套第 162 章 `binom_var` |
| `weierstrass` | `[0,1]` 上連續函數可被 Bernstein 多項式一致逼近 | Bernstein 機率論證：一致連續 + 有界 + 變異數估計 |

## 本章值得注意的 Lean 寫法

- **`obtain ⟨e2, he2, hee⟩ : ∃ e2, 0 < e2 ∧ e2 + e2 = ε := ⟨…, …, …⟩`**：先「宣告並證明」一個存在命題，再立刻拆開。好處是之後只需要知道 `e2` 的兩個性質，不用一直帶著 `ε * inv (1 + 1)` 這個長式子。
- **`obtain ⟨y, hy⟩ : ∃ y, y = natCast k * inv (natCast n) := ⟨_, rfl⟩` 再 `rw [← hy] at hk0 hk1 ⊢`**：替長式子取名字的技巧，效果類似 `generalize`。`at hk0 hk1 ⊢` 表示同時改寫兩個假設和目標。
- **`hn.2`**：本庫中 `a < b` 的定義是「`a ≤ b` 且 `a ≠ b`」（兩個條件的「且」），所以 `.2` 取出「不相等」那一半。配合 `e.symm` 就能得到 `n ≠ 0`，餵給 `mul_inv_cancel`。
- **`sumRange_congr (g := …) (fun k _ => by grind)`**：`(g := …)` 是**具名參數**語法，明確指定隱式參數 `g` 的值，告訴 Lean 要改寫成什麼形式。
- **`grind` 與 `mul_inv_cancel` 的分工**：`grind` 會做環的重排，但不會自己知道 `n · (1/n) = 1`（需要 `n ≠ 0`）。本章反覆使用的模式是：用 `show … = … * (n * inv n) by grind` 把式子重排出 `n * inv n`，再 `rw [i1, mul_one]` 消掉。
- **`le_of_not_lt`**：把「不是 `a < b`」轉成「`b ≤ a`」，用在 `by_cases` 的否定分支。

## 小結

本章只用了一個新定義和兩個主要定理，就把第 162 章的二項分布變異數轉化成分析學的 Weierstrass 逼近定理：Bernstein 多項式是二項分布下的期望值，誤差被「一致連續的部分」加上「變異數控制的尾巴」夾住。證明中用到的有界性（`continuousOn_bddAbove`）與一致連續（`heine_cantor`）都來自第 14 章，背後依靠實數的完備性公理。目前程式庫中沒有其他模組匯入 `Weierstrass`，它是機率與分析交會的一個獨立成果。
