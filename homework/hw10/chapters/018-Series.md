# 第 18 章　Series：實數級數、收斂判別法與指數函數

> 原始檔：`Minilib/Series.lean`（約 658 行）　依賴：`Sequence`（第 17 章）　新增公理：無

## 本章重點

這一章把第 17 章的數列極限用在「無窮多項相加」上，建立**級數**（series）的理論。結論先講：

- 定義**部分和** `partialSum` 與**級數和** `HasSum u S`（部分和數列收斂到 `S`）。
- 證明一整套**收斂判別法**：非負且部分和有界 ⇒ 收斂、**比較判別法**、**絕對收斂 ⇒ 收斂**（`hasSum_of_abs`）、**比值判別法**（三種版本）、**交錯級數判別法**（`alternating_series`）。
- 經典結果：**幾何級數** `Σ rⁿ = 1/(1 − r)`（`hasSum_geom`）、**調和級數發散**（`harmonic_diverges`）、等差與平方和公式、**n 維 Cauchy–Schwarz 不等式**。
- 用級數**定義指數函數** `exp x = Σ xⁿ/n!`，證明它對所有實數收斂、`exp 0 = 1`、`x ≥ 0` 時 `exp x ≥ 1 + x`。

整章沒有新公理，所有收斂性最後都回到第 17 章的**單調收斂定理**（本章刻意不用 Cauchy 判準）。後面的指數與對數（第 60、61 章）、積分（第 57 章）、黃金比例（第 19 章）、`e` 是無理數（第 101 章）、測度（第 104 章）等都會用到這裡的級數工具。

## 數學背景

### 級數就是「部分和的極限」

給一個數列 `u₀, u₁, u₂, …`，「`u₀ + u₁ + u₂ + ⋯` 的和」沒辦法真的加無限次，所以數學上定義：

- 第 `n` 個**部分和** `Sₙ = u₀ + u₁ + ⋯ + u_{n−1}`（前 `n` 項的和，`S₀ = 0`）。
- 若 `Sₙ → S`（第 17 章意義），就說**級數收斂、和是 `S`**，記作 `Σ uₙ = S`。

例：`1/2 + 1/4 + 1/8 + ⋯`，部分和是 `1 − 1/2ⁿ`，收斂到 `1`。

### 為什麼「非負＋有界」就夠

若每項 `uₙ ≥ 0`，部分和每次加一個非負數，所以 `Sₙ` **遞增**。第 17 章的單調收斂定理說：遞增且有上界就收斂。因此**非負級數收斂 ⇔ 部分和有界**。本章幾乎所有判別法都化歸成「找一個上界」。

### 本章的判別法

- **比較判別法**：`0 ≤ uₙ ≤ vₙ`，且 `Σ vₙ` 收斂，則 `Σ uₙ` 也收斂（`uₙ` 的部分和被 `vₙ` 的部分和壓住）。
- **絕對收斂 ⇒ 收斂**：若 `Σ |uₙ|` 收斂，則 `Σ uₙ` 收斂。技巧是把 `uₙ` 拆成**正部** `max(uₙ, 0)` 與**負部** `max(−uₙ, 0)`，兩者都非負、都 `≤ |uₙ|`，所以各自收斂；`uₙ = 正部 − 負部`。
- **比值判別法**：若從某項起 `u_{n+1} ≤ r·uₙ`（`r < 1`），則收斂。本庫不先證幾何級數，而是找一個**不變量**（每一步都不會變大的量）：`(1 − r)·Sₙ + uₙ`。它從第 `N` 項起遞減，所以 `Sₙ` 有界。極限形式：若 `u_{n+1}/uₙ → L < 1`，則收斂。
- **交錯級數判別法（Leibniz）**：若 `aₙ ≥ 0` 遞減且 `aₙ → 0`，則 `a₀ − a₁ + a₂ − a₃ + ⋯` 收斂。

### 兩個經典例子

- **幾何級數**：`1 + r + r² + ⋯ = 1/(1 − r)`，當 `|r| < 1`。關鍵是有限和公式 `(1 + r + ⋯ + r^{n−1})(1 − r) = 1 − rⁿ`，再加上 `rⁿ → 0`。
- **調和級數**：`1 + 1/2 + 1/3 + ⋯` **發散**。經典分組論證（Oresme）：`1/3 + 1/4 ≥ 1/2`、`1/5 + ⋯ + 1/8 ≥ 1/2`……每把項數加倍就多 `≥ 1/2`，所以 `H(2ᵏ) ≥ 1 + k/2`，部分和無上界。

### 指數函數

`exp x = 1 + x + x²/2! + x³/3! + ⋯`。對任意 `x`，項 `|x|ⁿ/n!` 的比值是 `|x|/(n+1)`，`n` 夠大時 `≤ 1/2`，用比值判別法加絕對收斂就得到收斂。收斂之後用「選一個極限」來定義 `exp x`。

## 定義與符號

### `partialSum`：部分和

```lean
/-- 前 `n` 項和 `u₀ + ⋯ + uₙ₋₁`。 -/
noncomputable def partialSum (u : Nat → Real) : Nat → Real
  | 0 => 0
  | n + 1 => partialSum u n + u n
```

遞迴定義：`partialSum u 0 = 0`，`partialSum u (n+1) = partialSum u n + u n`。注意它是「前 `n` 項」，所以 `partialSum u 1 = u 0`。因為實數 `Real` 是公理化的型別（第 12 章），無法真的計算，所以標 `noncomputable`。

### `HasSum`：級數和

```lean
/-- 級數 `Σ uₙ` 的和是 `S`：部分和收斂到 `S`。 -/
def HasSum (u : Nat → Real) (S : Real) : Prop := SeqTendsTo (partialSum u) S
```

完全照數學定義：「`Σ uₙ = S`」就是「部分和數列收斂到 `S`」。

### `expTerm` 與 `exp`

```lean
/-- `exp` 的第 `n` 項 `xⁿ/n!`（遞迴：`t₀ = 1`，`tₙ₊₁ = tₙ · x/(n+1)`）。 -/
noncomputable def expTerm (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => expTerm x n * x * inv (natCast n + 1)
```

沒有先定義階乘，而是用「前一項乘上 `x/(n+1)`」的遞迴得到 `xⁿ/n!`。這樣做的好處是比值 `t_{n+1}/tₙ = x/(n+1)` 直接就在定義裡。`natCast n` 是自然數 `n` 放進實數（第 12 章），`inv` 是倒數。

```lean
/-- **指數函數** `exp x = Σ xⁿ/n!`。 -/
noncomputable def exp (x : Real) : Real := Classical.choose (exp_summable x)

theorem hasSum_exp (x : Real) : HasSum (expTerm x) (exp x) :=
  Classical.choose_spec (exp_summable x)
```

`exp_summable x` 證明了「存在 `S` 使 `Σ expTerm x n = S`」。`Classical.choose` 從這個存在證明裡**取出**那個 `S` 當作 `exp x` 的值；`Classical.choose_spec` 保證取出的值真的是級數和。這是本庫常用的「先證存在、再取出來命名」的定義方式。

### `harm`：調和級數的項

```lean
/-- 調和級數的項 `1/(k + 1)`。 -/
noncomputable def harm (k : Nat) : Real := Field.inv (natCast k + 1)
```

從 `k = 0` 開始，所以 `harm 0 = 1`、`harm 1 = 1/2`……

## 招牌定理精講

### 定理：`Series.hasSum_of_abs`

- **Lean 敘述**：

```lean
theorem hasSum_of_abs {u : Nat → Real} {T : Real}
    (habs : HasSum (fun n => LinearOrderedField.abs (u n)) T) : ∃ S, HasSum u S := by
```

- **白話翻譯**：
  - `u`：任意實數列（項可正可負）。
  - `habs`：`Σ |uₙ|` 收斂，和為 `T`。
  - 結論：存在 `S` 使 `Σ uₙ = S`。

  一句話：**絕對收斂的級數一定收斂。**

- **證明思路**：
  1. 令正部 `pₙ = max(uₙ, 0)`、負部 `qₙ = max(−uₙ, 0)`。兩者都 `≥ 0` 且 `≤ |uₙ|`。
  2. 由比較判別法，`Σ pₙ = P`、`Σ qₙ = Q` 都收斂。
  3. 因為 `pₙ − qₙ = uₙ`，部分和也有 `S_n(u) = S_n(p) − S_n(q)`。
  4. 極限的加法與負號（第 17 章 `seq_add`、`seq_neg`）給出 `S_n(u) → P − Q`。

- **Lean 證明逐段解說**：

```lean
  have hpos0 : ∀ n, 0 ≤ max (u n) 0 := fun n => le_max_right _ _
  have hneg0 : ∀ n, 0 ≤ max (-u n) 0 := fun n => le_max_right _ _
  have hposle : ∀ n, max (u n) 0 ≤ LinearOrderedField.abs (u n) :=
    fun n => max_le (le_abs_self _) (abs_nonneg _)
  have hnegle : ∀ n, max (-u n) 0 ≤ LinearOrderedField.abs (u n) :=
    fun n => max_le (neg_le_abs_self _) (abs_nonneg _)
```

第 1 步：四個小事實。`max a 0 ≥ 0`（`le_max_right`）。`max(uₙ, 0) ≤ |uₙ|`：因為 `uₙ ≤ |uₙ|` 且 `0 ≤ |uₙ|`（`max_le`：兩者都 `≤ c` 則 max 也 `≤ c`）。負部同理，用 `−uₙ ≤ |uₙ|`。

```lean
  obtain ⟨P, hP, _⟩ := hasSum_of_le hpos0 hposle habs
  obtain ⟨Q, hQ, _⟩ := hasSum_of_le hneg0 hnegle habs
  have hsplit : ∀ n, max (u n) 0 - max (-u n) 0 = u n := fun n => by
    grind [LinearOrderedField.max]
```

第 2、3 步：用本章的比較判別法 `hasSum_of_le` 得到 `P`、`Q`（`_` 表示丟掉「和 `≤ T`」那部分）。`hsplit` 是逐項等式 `pₙ − qₙ = uₙ`，交給 `grind`，並用 `[LinearOrderedField.max]` 讓它展開 `max` 的定義（`max a b = if a ≤ b then b else a`）分情況討論。

```lean
  refine ⟨P - Q, ?_⟩
  have h := seq_add hP (seq_neg hQ)
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have e : partialSum u n = partialSum (fun k => max (u k) 0) n
      + -partialSum (fun k => max (-u k) 0) n := by
    rw [← sub_eq_add_neg, ← partialSum_sub]
    exact (partialSum_congr (fun k => hsplit k) n).symm
  rw [e]
  exact hN n hn
```

第 4 步：宣告和為 `P − Q`。`h` 說「`p` 的部分和加上 `−(q` 的部分和)」收斂到 `P + −Q`。接著把 `SeqTendsTo` 展開（`intro ε hε`），對第 `n` 項用等式 `e` 把 `u` 的部分和換成「`p` 的部分和 + `−(q` 的部分和)」，就和 `h` 給的不等式一模一樣。`e` 的證明用了兩個輔助引理：`partialSum_sub`（部分和對減法線性）和 `partialSum_congr`（逐項相等 ⇒ 部分和相等）。這裡 `P + −Q` 和 `P − Q` 在本庫定義上相同，所以 `hN n hn` 可以直接交差。

### 定理：`Series.harmonic_diverges`

- **Lean 敘述**：

```lean
theorem harmonic_diverges : ¬ ∃ S, HasSum harm S := by
```

- **白話翻譯**：不存在任何實數 `S` 使 `1 + 1/2 + 1/3 + ⋯ = S`。一句話：**調和級數發散。**

- **證明思路**：
  1. 兩個輔助引理：
     - `harm_double`：`n ≥ 1` 時 `H(2n) ≥ H(n) + 1/2`（`H(m)` 表示前 `m` 項和）。理由：從 `H(n)` 到 `H(2n)` 多加的 `n` 項是 `1/(n+1), …, 1/(2n)`，每一項都 `≥ 1/(2n)`，總共 `≥ n · 1/(2n) = 1/2`。
     - `harm_pow_two`：`H(2ᵏ) ≥ 1 + k/2`，對 `k` 歸納並用 `harm_double`。
  2. 反證：若 `Σ harm = S`，因為項都非負，部分和遞增，所以每個部分和都 `≤ S`（`le_lim_of_mono`）。
  3. 用 Archimedean 性質取 `k > 2S`，則 `k/2 > S`。
  4. `S < k/2 ≤ 1 + k/2 ≤ H(2ᵏ) ≤ S`，矛盾。

- **Lean 證明逐段解說**：

先看關鍵的 `harm_double`：

```lean
theorem harm_double {n : Nat} (hn : 1 ≤ n) :
    partialSum harm n + Field.inv (1 + 1) ≤ partialSum harm (n + n) := by
  rw [partialSum_split]
  refine add_le_add_left ?_ _
  -- …（省略：hpos、h2n）
  have hlow : ∀ i, i < n → Field.inv (natCast n + natCast n) ≤ harm (n + i) := fun i hi => by
    refine inv_le_inv (natCast_succ_pos (n + i)) ?_
    have := natCast_le_natCast (show n + i + 1 ≤ n + n by omega)
    rwa [natCast_add n n] at this
  refine le_trans _ _ _ ?_ (le_partialSum hlow)
  -- …（省略：證明 n · 1/(2n) = 1/2）
```

`partialSum_split` 把 `H(n + n)` 拆成 `H(n) + Σ_{i<n} harm(n + i)`，兩邊消去 `H(n)`（`add_le_add_left`），目標剩「後半段 `≥ 1/2`」。`hlow` 證每一項 `1/(n+i+1) ≥ 1/(2n)`（分母越大、倒數越小：`inv_le_inv`），其中 `n + i + 1 ≤ 2n` 交給 `omega`。`le_partialSum` 說「每項 `≥ c` ⇒ 前 `m` 項和 `≥ m·c`」，最後化簡 `n · 1/(2n) = 1/2`。

主定理：

```lean
  intro ⟨S, hS⟩
  have h0 : ∀ k, 0 ≤ harm k := fun k => le_of_lt (inv_pos (natCast_succ_pos k))
  have hbd := le_lim_of_mono (partialSum_mono h0) hS
```

`¬ P` 在 Lean 裡就是 `P → False`，所以 `intro ⟨S, hS⟩` 直接假設「有和 `S`」並拆開。`h0`：每項 `> 0`。`hbd`：部分和遞增且收斂到 `S`，所以每個部分和 `≤ S`（本章開頭的 `le_lim_of_mono`）。

```lean
  obtain ⟨k, hk⟩ := archimedean (S + S)
  have hc : (0 : Real) < Field.inv (1 + 1) := inv_pos one_add_one_pos
  have h1 : S < natCast k * Field.inv (1 + 1) := by
    have h := mul_lt_mul_right hk hc
    have e : (S + S) * Field.inv (1 + 1) = S := by
      have : (S + S) * Field.inv (1 + 1) = S * ((1 + 1) * Field.inv (1 + 1)) := by grind
      rw [this, Field.mul_inv_cancel _ (Ne.symm one_add_one_pos.right), mul_one]
    rwa [e] at h
```

第 3 步：Archimedean 性質（第 12 章）給出 `k` 使 `2S < k`。兩邊乘 `1/2` 得到 `S < k/2`。等式 `e` 證 `(S + S) · ½ = S`。

```lean
  have h2 := lt_of_lt_of_le h1 (le_trans _ _ _ (le_add_of_nonneg_left zero_le_one) (harm_pow_two k))
  exact lt_irrefl S (lt_of_lt_of_le h2 (hbd (2 ^ k)))
```

第 4 步：串起 `S < k/2 ≤ 1 + k/2 ≤ H(2ᵏ)`，再接上 `H(2ᵏ) ≤ S`，得到 `S < S`，用 `lt_irrefl` 收尾。

### 定理：`Series.alternating_series`

- **Lean 敘述**：

```lean
theorem alternating_series {a : Nat → Real} (h0 : ∀ n, 0 ≤ a n) (hdec : ∀ n, a (n + 1) ≤ a n)
    (hlim : SeqTendsTo a 0) : ∃ S, HasSum (fun k => npow (-1) k * a k) S := by
```

- **白話翻譯**：
  - `h0`：每項 `aₙ ≥ 0`。
  - `hdec`：遞減，`a_{n+1} ≤ aₙ`。
  - `hlim`：`aₙ → 0`。
  - 結論：`Σ (−1)ᵏ aₖ = a₀ − a₁ + a₂ − ⋯` 收斂。`npow x k` 是 `x` 的 `k` 次方（第 3 章，`npow x 0 = 1`、`npow x (n+1) = npow x n * x`）。

  一句話：**遞減趨於零的非負數列，正負交錯相加一定收斂**（例如 `1 − 1/2 + 1/3 − ⋯`）。

- **證明思路**：記部分和 `Sₘ`，並令 `Eₙ = S_{2n}`（偶數項部分和）。
  1. `S_{2n+1} = Eₙ + a_{2n}`；`E_{n+1} = Eₙ + a_{2n} − a_{2n+1}`。
  2. 因為 `a_{2n+1} ≤ a_{2n}`，`Eₙ` 遞增。
  3. 上界：`Eₙ + a_{2n} ≤ a₀`（奇數部分和遞減，從 `S₁ = a₀` 開始往下）。所以 `Eₙ ≤ a₀`。
  4. 單調收斂：`Eₙ → L`。又 `a_{2n} → 0`，所以奇數部分和 `S_{2n+1} = Eₙ + a_{2n} → L`。
  5. 偶數項和奇數項部分和都 → `L`，整個 `Sₘ → L`：取 `N = 2(N₁ + N₂)`，`m ≥ N` 時看 `m` 是奇數還是偶數。

- **Lean 證明逐段解說**：

```lean
  let u : Nat → Real := fun k => npow (-1) k * a k
  let E : Nat → Real := fun n => partialSum u (2 * n)
  -- `S(2n + 1) = E n + a(2n)`、`S(2n + 2) = E n + a(2n) − a(2n + 1)`
  have hO : ∀ n, partialSum u (2 * n + 1) = E n + a (2 * n) := fun n => by
    show partialSum u (2 * n) + npow (-1) (2 * n) * a (2 * n) = _
    rw [npow_neg_one_even, one_mul]
  have hE : ∀ n, E (n + 1) = E n + a (2 * n) - a (2 * n + 1) := fun n => by
    -- …（省略：展開兩步部分和，用 npow_neg_one_odd）
  have hEmono : ∀ n, E n ≤ E (n + 1) := fun n => by rw [hE]; have := hdec (2 * n); grind
```

第 1、2 步。`let` 給 `u`（交錯項）和 `E`（偶數部分和）取名字。`hO`、`hE` 用輔助引理 `npow_neg_one_even`（`(−1)^{2n} = 1`）與 `npow_neg_one_odd`（`(−1)^{2n+1} = −1`）展開。`hEmono` 把 `hE` 代入後，用 `a_{2n+1} ≤ a_{2n}` 交給 `grind` 做線性推理。

```lean
  have hObound : ∀ n, E n + a (2 * n) ≤ a 0 := by
    intro n
    induction n with
    | zero => show (0 : Real) + a 0 ≤ a 0; rw [zero_add]; exact le_refl _
    | succ n ih =>
      refine le_trans _ _ _ ?_ ih
      rw [hE, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      have := hdec (2 * n + 1)
      grind
  obtain ⟨L, hL, _⟩ := monotone_convergence hEmono
    ⟨a 0, fun n => le_trans _ _ _ (le_add_of_nonneg_right (h0 (2 * n))) (hObound n)⟩
```

第 3、4 步。`hObound` 對 `n` 歸納：歸納步要證 `E_{n+1} + a_{2n+2} ≤ Eₙ + a_{2n}`，代入 `hE` 後等價於 `a_{2n+2} ≤ a_{2n+1}`，正是 `hdec`。然後 `Eₙ ≤ Eₙ + a_{2n} ≤ a₀`，套第 17 章的 `monotone_convergence` 得到極限 `L`。

```lean
  have ha2 : SeqTendsTo (fun n => a (2 * n)) 0 := fun ε hε => by
    obtain ⟨N, hN⟩ := hlim ε hε
    exact ⟨N, fun n hn => hN (2 * n) (by omega)⟩
  have hOlim : SeqTendsTo (fun n => E n + a (2 * n)) (L + 0) := seq_add hL ha2
  rw [add_zero] at hOlim
```

`a_{2n}` 是 `aₙ` 的子列，同樣收斂到 0；`seq_add` 得奇數部分和 → `L + 0 = L`。

```lean
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N1, h1⟩ := hL ε hε
  obtain ⟨N2, h2⟩ := hOlim ε hε
  refine ⟨2 * (N1 + N2), fun m hm => ?_⟩
  cases Nat.mod_two_eq_zero_or_one m with
  | inl he =>
    obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
    exact h1 q (by omega)
  | inr ho =>
    obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
    show abs (partialSum u (2 * q + 1) - L) < ε
    rw [hO]; exact h2 q (by omega)
```

第 5 步。`Nat.mod_two_eq_zero_or_one m`：`m % 2` 是 0 或 1。偶數時把 `m` 寫成 `2q`（`obtain ⟨q, rfl⟩` 直接把 `m` 換掉），`q ≥ N1`；奇數時寫成 `2q + 1`，用 `hO` 換成 `Eq + a_{2q}`，`q ≥ N2`。所有「`q` 夠大」都由 `omega` 從 `m ≥ 2(N1 + N2)` 推出。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `lim_le_of_le` | 每項 `≤ T` 且 `uₙ → S` ⇒ `S ≤ T` | 反證：取 `ε = S − T`，第 `N` 項超過 `T` |
| `le_lim_of_mono` | 遞增數列收斂到 `L` ⇒ 每項 `≤ L` | 反證：若 `uₙ > L`，之後的項都 `≥ uₙ`，離不開 |
| `hasSum_unique` | 級數和唯一 | 直接用 `seq_unique` |
| `partialSum_mono` | 非負項 ⇒ 部分和遞增 | `le_add_of_nonneg_right` |
| `partialSum_congr`、`partialSum_congr_lt` | 逐項（或前 `n` 項）相等 ⇒ 部分和相等 | 對 `n` 歸納 |
| `partialSum_sub`、`partialSum_add`、`partialSum_const_mul` | 部分和對減、加、常數倍線性 | 歸納 + `grind` / `left_distrib` |
| `partialSum_nonneg`、`partialSum_zero` | 非負項部分和非負；零數列部分和是 0 | 歸納 |
| `eq_zero_of_partialSum_eq_zero` | 非負項部分和為 0 ⇒ 前 `n` 項全為 0 | 歸納，`a + b = 0` 且兩者非負 ⇒ 都是 0 |
| `hasSum_of_nonneg_bdd` | 非負且部分和有界 ⇒ 收斂 | 直接套 `monotone_convergence` |
| `hasSum_of_le` | 比較判別法：`0 ≤ uₙ ≤ vₙ`、`Σ vₙ = T` ⇒ `Σ uₙ = S ≤ T` | 部分和逐項比較，再用單調收斂 |
| `hasSum_of_ratio_half` | 從第 `N` 項起 `2u_{n+1} ≤ uₙ` ⇒ 收斂 | 不變量 `Sₙ + 2uₙ` 遞減，給出上界 |
| `hasSum_of_ratio_le` | 從第 `N` 項起 `u_{n+1} ≤ r·uₙ`（`r < 1`）⇒ 收斂 | 不變量 `(1 − r)Sₙ + uₙ` 遞減，再除以 `1 − r` |
| `ratio_test` | 正項且 `u_{n+1}/uₙ → L < 1` ⇒ 收斂 | 取 `r = L + (1 − L)/2`，從某項起比值 `< r` |
| `ratio_test_abs` | `aₙ ≠ 0` 且 `|a_{n+1}|/|aₙ| → L < 1` ⇒ 收斂 | 對 `|aₙ|` 用 `ratio_test`，再用絕對收斂 |
| `gauss_sum` | `2·(0 + 1 + ⋯ + n) = n(n+1)` | 歸納 + `grind` |
| `sum_odd` | `1 + 3 + ⋯ + (2n − 1) = n²` | 歸納，`generalize` 後 `grind` |
| `six_eq`、`sum_sq_step` | `6 = 1+1+1+1+1+1`；平方和的歸納步代數恆等式 | 展開字面值；`grind` |
| `sum_sq` | `6·(0² + 1² + ⋯ + n²) = n(n+1)(2n+1)` | 歸納 + `sum_sq_step` |
| `cauchy_schwarz_sum` | `(Σ aᵢbᵢ)² ≤ (Σ aᵢ²)(Σ bᵢ²)` | 判別式法：`Σ(aᵢt + bᵢ)² ≥ 0`，取 `t = −B/A`；`A = 0` 另外處理 |
| `npow_neg_one_even`、`npow_neg_one_odd` | `(−1)^{2n} = 1`、`(−1)^{2n+1} = −1` | 歸納 / `npow_succ` |
| `natCast_succ_pos` | `n + 1 > 0`（在實數裡） | `natCast_nonneg` + `grind` |
| `expTerm_nonneg` | `x ≥ 0` ⇒ `xⁿ/n! ≥ 0` | 歸納，非負數相乘 |
| `abs_expTerm` | `|xⁿ/n!| = |x|ⁿ/n!` | 歸納 + `abs_mul` |
| `expTerm_ratio` | `y ≥ 0` 時從某項起 `2t_{n+1} ≤ tₙ` | Archimedean 取 `N > 2y`，則 `2y/(n+1) ≤ 1` |
| `exp_summable` | `Σ xⁿ/n!` 對所有實數 `x` 收斂 | `|x|` 版用 `hasSum_of_ratio_half`，再 `hasSum_of_abs` |
| `exp_zero` | `exp 0 = 1` | 部分和從第 1 項起恆為 1，再用和的唯一性 |
| `partialSum_expTerm_two` | 前兩項和是 `1 + x` | 展開定義 |
| `one_add_le_exp`、`one_le_exp` | `x ≥ 0` ⇒ `1 + x ≤ exp x`，因此 `1 ≤ exp x` | 部分和 `≤` 極限（`le_lim_of_mono`） |
| `abs_npow` | `|xⁿ| = |x|ⁿ` | 歸納 + `abs_mul` |
| `npow_tendsto_zero` | `0 ≤ s < 1` ⇒ `sⁿ → 0` | 遞減有界收斂到 `L`，平移得 `L = sL`，所以 `L = 0` |
| `partialSum_geom` | `(1 + r + ⋯ + r^{n−1})(1 − r) = 1 − rⁿ` | 歸納 + `grind` |
| `hasSum_geom` | `|r| < 1` ⇒ `Σ rⁿ = 1/(1 − r)` | 部分和 `= (1 − rⁿ)/(1 − r)`，再用 `rⁿ → 0` 與極限代數 |
| `partialSum_split` | `S(n + m) = S(n) + Σ_{i<m} u(n + i)` | 對 `m` 歸納 |
| `le_partialSum` | 前 `m` 項都 `≥ c` ⇒ 和 `≥ m·c` | 歸納 |
| `harm_double`、`harm_pow_two` | `H(2n) ≥ H(n) + 1/2`；`H(2ᵏ) ≥ 1 + k/2` | 見精講 |

## 本章值得注意的 Lean 寫法

- **用 `show` 展開遞迴定義**：例如 `show partialSum u n + u n = partialSum v n + v n`。`partialSum u (n+1)` 依定義「就是」`partialSum u n + u n`，`show` 把目標換成這個比較好操作的寫法（兩者定義上相等，Lean 會自動檢查）。
- **`generalize natCast n = x`**：把式子裡所有 `natCast n` 換成一個新變數 `x`，讓 `grind` 把它當普通實數處理，不會被定義細節干擾。`generalize hA : … = A` 還會額外留下等式 `hA` 供之後改寫。
- **`obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩`**：先就地證明一個存在命題，再用 `rfl` 模式把 `m` 直接替換成 `2 * q`。
- **`obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn`**：由 `N ≤ n` 得到 `n = N + k`，並把 `n` 換掉——處理「從第 `N` 項起」的標準技巧。
- **`cases em (A = 0) with`**：`em` 是排中律（excluded middle）`p ∨ ¬p`，用來分「`A = 0`」與「`A ≠ 0`」兩種情況。
- **`intro ⟨S, hS⟩`**：證明 `¬ ∃ S, …` 時，直接在 `intro` 裡拆開存在量詞。
- **`grind [LinearOrderedField.max]`**：告訴 `grind` 可以展開 `max` 的定義。
- **`funext`**：函數外延性——兩個函數在每一點相等，則兩函數相等（`hasSum_geom`、`exp_summable` 用來替換整個數列）。
- **`Classical.choose` 定義 `exp`**：見「定義與符號」。
- **`rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]`**：就地證明一個自然數等式再拿來改寫。
- **`(v := fun _ => 0)`**：呼叫引理時指定隱式參數。

## 小結

本章把「無窮和」定義成「部分和的極限」，並靠第 17 章的單調收斂定理推出比較、絕對收斂、比值、交錯級數等判別法，證明幾何級數求和與調和級數發散，最後用 `Σ xⁿ/n!` 定義了指數函數 `exp`。全章零新公理。

直接 `import Minilib.Series` 的有：第 19 章（`GoldenRatio`）、第 57 章（`Integral`）、第 60 章（`Exp`，會補上 `exp(x+y) = exp x · exp y` 等本章刻意暫緩的性質）、第 74 章（`InvSquares`）、第 75–77、79 章（各種平均與不等式）、第 88 章（`DoubleSeries`）、第 91 章（`Contraction`）、第 101 章（`EIrrational`）、第 102 章（`VectorNorm`）與第 104 章（`Measure`）。
