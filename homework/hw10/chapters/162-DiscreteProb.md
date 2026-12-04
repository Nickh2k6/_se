# 第 162 章　DiscreteProb：離散機率——均勻分佈、期望值、Markov／Chebyshev 與二項分布的弱大數法則

> 原始檔：`Minilib/DiscreteProb.lean`（約 602 行）　依賴：`Prob`（第 160 章）、`Stats`（第 161 章）、`Binomial`（第 6 章）、`Sequence`（第 17 章）　新增公理：無

## 本章重點

這一章把第 160 章的「機率公理」（`ProbSpace`）和第 161 章的「有限統計」（總和、平均數、變異數）接在一起，建立一套**離散機率**的基本工具，而且**整章零公理**。具體做了五件事：

1. 證明「非空串列上的均勻分佈」滿足全部機率公理（`uniformProbSpace`），也就是替第 160 章那組抽象公理找到一個具體的模型。
2. 證明 n 個事件版本的**全機率公式**（`p_total_list`、`p_total_list_univ`）。
3. 定義**期望值** `expectation`，證明它的線性性，並證明機率論最基本的兩個不等式：**Markov 不等式**（`markov`）與 **Chebyshev 不等式**（`chebyshev`）。
4. 定義**二項分布** `binomPmf`，證明它的機率總和為 1、**期望值是 `np`**（`binom_mean`）、**變異數是 `np(1 − p)`**（`binom_var`）。
5. 最後用 Chebyshev 推出**伯努利的弱大數法則**（`weak_lln`、`weak_lln_tendsTo`）：丟 n 次銅板，正面比例偏離 p 超過 ε 的機率會趨近 0。

招牌定理是 `markov`、`binom_var` 與 `weak_lln_tendsTo`。後面的第 164 章（`Weierstrass`，用 Bernstein 多項式證明 Weierstrass 逼近定理）就是直接拿本章的二項分布結果來用。

## 數學背景

### 均勻分佈與「機率公理的模型」

第 160 章用一個型別類別（type class，可以想成「一組必須提供的資料與性質」）`ProbSpace` 描述機率空間：

```lean
class ProbSpace (Ω : Type) where
  P : Set Ω → Real
  p_nonneg : ∀ s : Set Ω, 0 ≤ P s
  p_empty : P ∅ = 0
  p_full : P Set.univ = 1
  p_add : ∀ s t : Set Ω, Set.Disjoint s t → P s + P t = P (s ∪ t)
```

也就是：機率非負、空集合機率 0、全集機率 1、不相交事件的機率可以相加（有限可加性）。

光寫公理還不夠——要是公理彼此矛盾，那從它可以推出任何東西。最直接的檢查方法就是**找一個具體的例子滿足所有公理**，這叫做公理的「模型」。本章的模型是最簡單的**均勻分佈**：給一個非空的串列（list）`xs`，事件 `s` 的機率定義為

`P(s) = （xs 中滿足 s 的元素個數）/（xs 的長度）`

例如 `xs = [1, 2, 3, 4, 5, 6]`（公正骰子），事件「偶數」的機率就是 `3/6 = 1/2`。注意這裡用串列而不是集合，所以重複的元素會被重複計數——這正好可以表示「不均勻」的情況，例如 `[正, 正, 反]` 就是一個正面機率 2/3 的銅板。

### 期望值、Markov 與 Chebyshev

在均勻模型上，隨機變數就是一個函式 `f : α → Real`，**期望值**（expectation，平均會得到多少）就是 `f` 在所有樣本點上的平均：`E[f] = (f(x₁) + ⋯ + f(xₙ)) / n`。

**Markov 不等式**：若 `f ≥ 0`、`c > 0`，則
`P(f ≥ c) ≤ E[f] / c`。
直覺：如果全班平均考 20 分，那至少考 80 分的人不可能超過 1/4——不然光這些人的分數加起來就超過總分了。

紙筆證明：令 `A = {x : f(x) ≥ c}`。
`n · E[f] = Σ_{全部} f(x) ≥ Σ_{x∈A} f(x) ≥ |A| · c`，兩邊除以 `n·c` 就得到 `|A|/n ≤ E[f]/c`。

**Chebyshev 不等式**：把 Markov 套用到 `f(x) = (x − 平均)²` 上，就得到
`P((X − μ)² ≥ c) ≤ Var(X) / c`。
意思是：變異數小，資料就不太可能離平均很遠。

### 二項分布

**二項分布**（binomial distribution）`B(n, p)`：獨立丟 n 次正面機率為 p 的銅板，正面次數 X 恰好是 k 的機率是

`P(X = k) = C(n, k) · pᵏ · (1 − p)ⁿ⁻ᵏ`。

三個經典結果：
- **總和為 1**：由二項式定理 `Σ_k C(n,k) pᵏ (1−p)ⁿ⁻ᵏ = (p + (1 − p))ⁿ = 1ⁿ = 1`。
- **期望值 `E[X] = np`**：關鍵是**吸收恆等式**（absorption identity）`k · C(n, k) = n · C(n − 1, k − 1)`，把 `k` 吸收進組合數，剩下的又是一個二項式展開。
- **變異數 `Var X = np(1 − p)`**：先算「二階階乘動差」`E[X(X − 1)] = n(n − 1)p²`（用兩次吸收恆等式），再利用 `k² = k(k − 1) + k` 拼出 `E[(X − np)²]`。

### 弱大數法則

**弱大數法則**（weak law of large numbers）說：丟很多次銅板，正面的**比例** `X/n` 會「在機率上」接近 p。精確地說，對任意 ε > 0，

`P(|X/n − p| ≥ ε) → 0`（當 n → ∞）。

證明只要一行 Chebyshev：`P(|X − np| ≥ nε) ≤ Var X / (nε)² = np(1−p)/(n²ε²) = p(1−p)/(nε²)`，右邊隨 n 變大趨近 0。

## 定義與符號

### `setFilter`：依集合過濾串列

```lean
noncomputable def setFilter (s : Set α) : List α → List α
  | [] => []
  | x :: xs => if s x then x :: setFilter s xs else setFilter s xs
```

- `s : Set α`：在本庫裡集合就是謂詞 `α → Prop`（第 11 章），所以 `s x` 表示「x 屬於 s」。
- 用遞迴（見第 1 章的模式比對）逐一檢查：空串列留下空串列；否則看頭元素 `x` 是否在 `s` 裡，是就保留。
- 為什麼要 `noncomputable`（不可計算）？因為 `s x` 是一個任意命題，電腦不一定能判斷真假；這裡靠檔案開頭的 `open scoped Classical`（古典邏輯：每個命題都「可判定」，但沒有演算法）才能寫 `if s x then …`，代價就是這個函式不能真的執行。

### `uniform`：均勻分佈

```lean
noncomputable def uniform (xs : List α) (s : Set α) : Real :=
  natCast (setFilter s xs).length / natCast xs.length
```

`natCast` 把自然數轉成實數。這就是「命中個數 / 總個數」。

### `uniformProbSpace`：機率公理的模型

```lean
noncomputable def uniformProbSpace (xs : List α) (hne : xs ≠ []) :
    ProbSpace α where
  P := uniform xs
  p_nonneg := by
    intro s
    refine mul_nonneg (natCast_nonneg _) ?_
    exact le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne)))
  p_empty := uniform_empty xs
  p_full := uniform_full xs hne
  p_add := by
    intro s t hd
    -- …（省略：把兩邊展開成「計數 × 長度的倒數」）
    rw [length_setFilter_union hd, natCast_add, Ring.right_distrib]
```

這是用 `where` 語法一個欄位一個欄位地填出 `ProbSpace α` 的實例：
- `P` 就是 `uniform xs`。
- `p_nonneg`：計數非負、長度的倒數為正，相乘非負。
- `p_empty`、`p_full`：分別由 `uniform_empty`、`uniform_full`（需要 `xs` 非空，否則分母是 0）給出。
- `p_add`：關鍵是 `length_setFilter_union`——不相交的 `s`、`t`，聯集過濾出的個數等於各自個數相加；再用分配律 `(a + b)·c = a·c + b·c`。

### `PairwiseDisjoint`：事件串列兩兩不相交

```lean
def PairwiseDisjoint : List (Set Ω) → Prop
  | [] => True
  | t :: ts' => (∀ s' ∈ ts', Disjoint t s') ∧ PairwiseDisjoint ts'
```

遞迴定義：空串列自然成立；否則頭 `t` 跟後面每一個都不相交，而且後面那串自己也兩兩不相交。

### `expectation`：期望值

```lean
noncomputable def expectation (xs : List α) (f : α → Real) : Real :=
  mean (xs.map f)
```

把 `f` 作用在每個樣本點上（`xs.map f`），再取第 161 章的平均數 `mean`（`listSum xs / natCast xs.length`）。

### `binomPmf`：二項分布

```lean
noncomputable def binomPmf (n : Nat) (p : Real) (k : Nat) : Real := term p (1 - p) n k
```

`term` 來自第 6 章（`Binomial`），定義是 `term a b n k = nsmul (choose n k) (npow a k * npow b (n - k))`，也就是二項式展開的第 k 項 `C(n,k)·aᵏ·bⁿ⁻ᵏ`。這裡 `nsmul m x` 是「把 x 自己加 m 次」（等於 `m·x`），`npow` 是自然數次方。所以 `binomPmf n p k = C(n,k)·pᵏ·(1−p)ⁿ⁻ᵏ`。

### `devProb`：偏差機率

```lean
open scoped Classical in
noncomputable def devProb (n : Nat) (p ε : Real) : Real :=
  sumRange (fun k => if natCast n * ε ≤ abs (natCast k - natCast n * p) then binomPmf n p k else 0) (n + 1)
```

`sumRange f m` 是 `f 0 + f 1 + ⋯ + f (m−1)`。這個式子把所有「`|k − np| ≥ nε`」的 k 的機率加起來，也就是 `P(|X − np| ≥ nε) = P(|X/n − p| ≥ ε)`。

## 招牌定理精講

### 定理：`Minilib.Stats.markov`

- **Lean 敘述**：

```lean
theorem markov (xs : List α) (hne : xs ≠ []) (f : α → Real)
    (hpos : ∀ x ∈ xs, 0 ≤ f x) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ f x) ≤ expectation xs f / c := by
```

- **白話翻譯**：
  - `xs`：樣本點組成的非空串列（`hne`），代表一個均勻機率空間。
  - `f`：一個隨機變數，在每個樣本點上都非負（`hpos`）。
  - `c`：一個正的門檻（`hc`）。
  - `fun x => c ≤ f x`：事件「`f(x) ≥ c`」（一個集合就是一個謂詞）。
  - 結論：`P(f ≥ c) ≤ E[f] / c`。

- **證明思路**：
  1. 把 `a ≤ b / c` 換成 `a · c ≤ b`（因為 c > 0）。
  2. 令 A 為過濾後的串列（`f ≥ c` 的樣本點）。A 裡每個值都 ≥ c，所以 `|A| · c ≤ Σ_{A} f`。
  3. 因為 f 非負，`Σ_{A} f ≤ Σ_{全部} f`。
  4. 兩邊都乘上 `1/n`，左邊是 `P(A)·c`，右邊是 `E[f]`。

- **Lean 證明逐段解說**：

第一段：把期望值與均勻機率都寫成「總和 × 長度倒數」的形式，並把除法換成乘法。

```lean
  have hexp : expectation xs f
      = listSum (xs.map f) * inv (natCast xs.length : Real) := by
    show listSum (xs.map f) / natCast (xs.map f).length
        = listSum (xs.map f) * inv (natCast xs.length : Real)
    rw [Field.div_eq_mul_inv, List.length_map]
  rw [le_div_iff_mul_le hc]
  have huniform : uniform xs (fun x => c ≤ f x)
      = natCast (setFilter (fun x => c ≤ f x) xs).length
        * inv (natCast xs.length : Real) := rfl
```

- `show` 把目標換成定義上相等的樣子（`expectation` 展開成 `mean`，`mean` 展開成除法）。
- `List.length_map`：`(xs.map f).length = xs.length`。
- `le_div_iff_mul_le hc`：本章前面證的輔助引理，`a ≤ b / c ↔ a · c ≤ b`，對應紙筆的步驟 1。
- `huniform` 用 `rfl` 證明，因為它就是 `uniform` 的定義（除法 `a / b` 在本庫定義上就是 `a * inv b`）。

第二段：步驟 2——過濾後的值都 ≥ c，所以總和 ≥ 個數 × c。

```lean
  have hcount : natCast ((setFilter (fun x => c ≤ f x) xs).map f).length * c
      ≤ listSum ((setFilter (fun x => c ≤ f x) xs).map f) := by
    refine listSum_ge_mul_const c fun x hx => ?_
    have hx2 := List.mem_map.mp hx
    cases hx2 with
    | intro z hz =>
      rw [← hz.right]
      exact (mem_setFilter_iff hz.left).right
  rw [List.length_map] at hcount
```

- `listSum_ge_mul_const`：「串列每個元素都 ≥ c，則總和 ≥ 長度 × c」。剩下要證每個元素都 ≥ c。
- `List.mem_map.mp hx`：`x` 在 `map f` 的結果裡，表示存在某個 `z` 使 `f z = x`。
- `mem_setFilter_iff`：過濾後串列裡的元素一定滿足條件，所以 `c ≤ f z`。

第三段：步驟 3——過濾後的總和不超過全部的總和。

```lean
  have hall : listSum ((setFilter (fun x => c ≤ f x) xs).map f)
      ≤ listSum (xs.map f) :=
    listSum_filter_le (fun x => c ≤ f x) xs f hpos
```

`listSum_filter_le` 對串列歸納：被丟掉的元素都是非負的，丟掉只會讓總和變小。這裡用到 `hpos`。

第四段：步驟 4——兩次「乘上正數保持不等式」，用 `le_trans` 串起來。

```lean
  rw [huniform, h1]
  refine le_trans _ _ _ (mul_le_mul_right hcount
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))) ?_
  refine le_trans _ _ _ (mul_le_mul_right hall
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))) ?_
  rw [← hexp.symm]
  exact le_refl (listSum (xs.map f) * inv (natCast xs.length : Real))
```

- `h1`（前面證的小等式）只是把 `計數 · (1/n) · c` 重排成 `計數 · c · (1/n)`。
- `mul_le_mul_right h hk`：若 `a ≤ b` 且 `0 ≤ k`，則 `a·k ≤ b·k`。這裡的 k 是 `1/n`，用 `inv_pos`（正數的倒數為正）加上 `list_length_pos hne`（非空串列長度 > 0）證明它非負。
- 兩次 `le_trans`（遞移律）串成：`P(A)·c = |A|·c/n ≤ (Σ_A f)/n ≤ (Σ f)/n = E[f]`。

有了 Markov，Chebyshev 就是一行：

```lean
theorem chebyshev (xs : List Real) (hne : xs ≠ []) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ Ring.sq (x - mean xs)) ≤ variance xs / c :=
  markov xs hne (fun x => Ring.sq (x - mean xs))
    (fun x (_ : x ∈ xs) => sq_nonneg (x - mean xs)) c hc
```

因為第 161 章的 `variance xs` 定義就是 `mean (xs.map fun x => Ring.sq (x - mean xs))`，它在定義上正好等於 `expectation xs (fun x => Ring.sq (x - mean xs))`，所以直接把 Markov 套在 `f(x) = (x − μ)²` 上即可；非負性來自 `sq_nonneg`（平方非負）。

### 定理：`Minilib.Stats.binom_var`

- **Lean 敘述**：

```lean
theorem binom_var (n : Nat) (p : Real) :
    sumRange (fun k => (natCast k - natCast n * p) * (natCast k - natCast n * p) * binomPmf n p k) (n + 1)
      = natCast n * p * (1 - p) := by
```

- **白話翻譯**：
  - `n`：試驗次數；`p`：每次成功的機率（注意這個定理**不需要** `0 ≤ p ≤ 1`，它是一個純代數恆等式）。
  - 左邊是 `Σ_{k=0}^{n} (k − np)² · P(X = k)`，也就是二項分布的變異數 `E[(X − E X)²]`。
  - 結論：`B(n, p)` 的變異數等於 `np(1 − p)`。

- **證明思路**：
  1. 展開平方並利用 `k² = k(k−1) + k`：
     `(k − np)² = k(k−1) + (1 − 2np)·k + (np)²`。
  2. 對 k 加總，三項分別是
     - `Σ k(k−1) P(X=k) = n(n−1)p²`（`binom_fact2`，二階階乘動差），
     - `Σ k P(X=k) = np`（`binom_mean`），
     - `Σ P(X=k) = 1`（`binomPmf_sum`）。
  3. 代入：`n(n−1)p² + (1 − 2np)·np + (np)² = np − np² = np(1 − p)`。

- **Lean 證明逐段解說**：

第一段：逐點恆等式（步驟 1）。

```lean
  have hpt : ∀ k, (natCast k - natCast n * p) * (natCast k - natCast n * p) * binomPmf n p k
      = natCast (k * (k - 1)) * binomPmf n p k
        + (1 + -(natCast n * p + natCast n * p)) * (natCast k * binomPmf n p k)
        + natCast n * p * (natCast n * p) * binomPmf n p k := fun k => by
    have := natCast_sq_eq k
    grind
```

- 這裡的 `(1 + -(np + np))` 就是 `1 − 2np`。
- 難點是 `natCast (k * (k - 1))`：自然數的減法是「截斷減法」（`0 − 1 = 0`），`grind` 不能直接把它當成實數的 `k(k−1)`。所以先準備好 `natCast_sq_eq k`：`natCast (k * (k - 1)) + natCast k = natCast k * natCast k`（本章前面對 k 分 0 與 k+1 兩種情況證明）。有了這條等式，剩下就是環恆等式加上一條線性關係，交給 `grind`（Lean 的自動化 tactic，在本庫用來處理環恆等式與線性算術）。

第二段：把總和拆成三個總和，代入三個已知結果（步驟 2）。

```lean
  rw [sumRange_congr (fun k _ => hpt k), sumRange_add, sumRange_add, ← mul_sumRange, ← mul_sumRange,
    binom_fact2, binom_mean, binomPmf_sum, mul_one]
```

- `sumRange_congr`：逐項相等則總和相等，用 `hpt` 換掉每一項。
- `sumRange_add`：`Σ (f + g) = Σ f + Σ g`，用兩次拆成三個總和。
- `← mul_sumRange`：把常數提出總和外面，`Σ c·f = c·Σ f`。
- 然後依序代入 `binom_fact2`（`n(n−1)p²`）、`binom_mean`（`np`）、`binomPmf_sum`（`1`）。

第三段：最後的代數化簡（步驟 3）。

```lean
  have := natCast_sq_eq n
  grind
```

又遇到 `natCast (n * (n - 1))`，同樣先給 `grind` 一條 `natCast (n*(n−1)) + n = n·n` 的等式，它就能把 `n(n−1)p² + (1 − 2np)np + (np)²` 化簡成 `np(1 − p)`。

**補充：`binom_mean` 怎麼證的？** 它直接借用第 6 章的 `sum_nsmul_term`：

`Σ_k k · C(n+1, k) aᵏ bⁿ⁺¹⁻ᵏ = (n+1) · a · (a + b)ⁿ`

（這個式子背後就是吸收恆等式 `succ_mul_choose`：`(k + 1)·C(n + 1, k + 1) = (n + 1)·C(n, k)`。）代入 `a = p`、`b = 1 − p`，再用 `add_comm`、`sub_add_cancel` 把 `p + (1 − p)` 變成 `1`、`one_npow` 讓 `1ⁿ = 1`，就得到 `(n+1)·p`。`n = 0` 的情況單獨處理（總和只有一項 `0 · P(X=0) = 0`）。`binom_fact2` 也是同樣的模式，用 `sum_nsmul2_term`，並且要把 n = 0、1 分開處理（`match n with | 0 | 1 | m + 2`）。

### 定理：`Minilib.Stats.weak_lln_tendsTo`（以及 `weak_lln`）

先看定量版本：

```lean
theorem weak_lln {p ε : Real} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (n : Nat) :
    natCast (n + 1) * (ε * ε) * devProb (n + 1) p ε ≤ p * (1 - p) := by
```

再看極限版本：

- **Lean 敘述**：

```lean
theorem weak_lln_tendsTo {p ε : Real} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    SeqTendsTo (fun n => devProb (n + 1) p ε) 0 := by
```

- **白話翻譯**：
  - `p` 是銅板正面機率，要求 `0 ≤ p ≤ 1`（這樣 `binomPmf` 才都非負）；`ε > 0` 是允許的誤差。
  - `devProb (n + 1) p ε` 是「丟 n+1 次，正面比例偏離 p 至少 ε」的機率。用 `n + 1` 而不是 `n`，是為了避開 n = 0 時除以 0 的麻煩。
  - `SeqTendsTo u L`（第 17 章）是數列收斂的 ε-N 定義：`∀ ε > 0, ∃ N, ∀ n ≥ N, |u n − L| < ε`。
  - `weak_lln`：`N · ε² · P(|X/N − p| ≥ ε) ≤ p(1 − p)`，其中 `N = n + 1`。
  - `weak_lln_tendsTo`：這個機率隨試驗次數增加而趨近 0。

- **證明思路**：
  1. （`weak_lln`）對 `c = Nε` 用二項分布的 Chebyshev 不等式 `binom_chebyshev`：`c² · P(|X − Np| ≥ c) ≤ Np(1−p)`，即 `N²ε² · devProb ≤ Np(1−p)`；兩邊除以 N。
  2. （`weak_lln_tendsTo`）由第 1 步，`devProb(N) ≤ K / N`，其中 `K = p(1−p)/ε²`。
  3. 機率非負，所以 `0 ≤ devProb ≤ K/N`，而 `K/N → 0`，由**夾擠定理**得 `devProb → 0`。

- **Lean 證明逐段解說**：

`weak_lln` 的核心：

```lean
  have hN : (0 : Real) < natCast (n + 1) := natCast_pos _ (Nat.succ_pos n)
  have h := binom_chebyshev hp0 hp1 (mul_pos hN hε) (n + 1)
  -- 兩邊除以 `N`
  have h2 := mul_le_mul_left h (inv (natCast (n + 1))) (le_of_lt (inv_pos hN))
```

`binom_chebyshev` 的 `c` 取成 `N * ε`（用 `mul_pos` 證它是正的），然後兩邊左乘 `1/N`。後面的 `e1`、`e2` 是兩條代數等式，把「`1/N · (Nε · Nε · devProb)`」化成「`N · ε² · devProb`」、「`1/N · (N p (1−p))`」化成「`p(1−p)`」，最後 `rwa [e1, e2] at h2` 改寫完直接當答案。中間有一行 `unfold devProb at e1 ⊢`，因為 `binom_chebyshev` 的結論是展開後的 `sumRange (fun k => if …)` 形式，要把 `devProb` 也展開才對得上。

`weak_lln_tendsTo` 第一段：上界 `devProb ≤ K / (n + 1)`（步驟 2）。

```lean
  let K := p * (1 - p) * inv (ε * ε)
  have hεε : 0 < ε * ε := mul_pos hε hε
  have hupper : ∀ n, devProb (n + 1) p ε ≤ K * inv (natCast n + 1) := fun n => by
    have hN : (0 : Real) < natCast (n + 1) := natCast_pos _ (Nat.succ_pos n)
    have h := mul_le_mul_right (weak_lln hp0 hp1 hε n)
      (le_of_lt (mul_pos (inv_pos hεε) (inv_pos hN)))
    -- …（省略：等式 e 把左邊化簡成 devProb）
    rw [e] at h
    refine le_trans _ _ _ h (le_of_eq ?_)
    exact (mul_assoc (p * (1 - p)) (inv (ε * ε)) (inv (natCast n + 1))).symm
```

把 `weak_lln` 兩邊乘上 `1/(ε² N)`。注意 `natCast (n + 1)` 和 `natCast n + 1` 在本庫是定義上相等的（`natCast` 的遞迴定義就是 `natCast (m+1) = natCast m + 1`），所以最後能接上。

第二段：下界（機率非負）。

```lean
  have hnn : ∀ n, 0 ≤ devProb (n + 1) p ε := fun n =>
    sumRange_nonneg (fun k => by
      split
      · exact binomPmf_nonneg hp0 hp1 _ _
      · exact le_refl 0) _
```

`split` 把 `if … then … else …` 拆成兩種情況：成立時是 `binomPmf`，用 `binomPmf_nonneg`（這裡才用到 `0 ≤ p ≤ 1`）；不成立時是 `0`。

第三段：夾擠（步驟 3）。

```lean
  have hw := seq_const_mul K RealAnalysis.seq_inv_nat
  rw [mul_zero] at hw
  exact seq_squeeze hnn hupper (seq_const 0) hw
```

- `RealAnalysis.seq_inv_nat`（第 17 章）：`1/(n+1) → 0`。
- `seq_const_mul K`：乘上常數 K 後極限變成 `K · 0`，再用 `mul_zero` 化成 `0`。
- `seq_squeeze`（夾擠定理）：下界數列 `0`（`seq_const 0`）和上界數列 `K/(n+1)` 都趨近 0，夾在中間的 `devProb` 也趨近 0。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `setFilter_cons` | `setFilter` 對 `x :: xs` 的展開式 | `rfl`（就是定義） |
| `setFilter_empty` | 用空集合過濾得到空串列 | 對串列歸納，空集合不含任何元素 |
| `length_setFilter_univ` | 用全集過濾，長度不變 | 對串列歸納 |
| `length_setFilter_union` | `s`、`t` 不相交時，`#(s ∪ t) = #s + #t` | 對串列歸納，對頭元素屬於 s、t 分三種情況，最後 `omega` |
| `uniform_empty` / `uniform_full` | 均勻分佈下 `P(∅) = 0`、`P(全集) = 1`（後者要非空） | 改寫成計數後化簡；後者用 `mul_inv_cancel` |
| `setFilter_ne_nil_of_mem` | 若某個 `x ∈ xs` 滿足 `s`，過濾結果非空 | 對串列歸納，對 `x` 在頭或尾分情況 |
| `uniform_pos` | 事件命中至少一個樣本點，則機率嚴格為正 | 分子、分母都正，用 `mul_pos` |
| `ProbSpace.mem_foldr_union` | 屬於一串集合的聯集 ⇒ 屬於其中某一個 | 對串列歸納，用排中律 `em` 分情況 |
| `ProbSpace.p_total_list` | 事件兩兩不相交時 `P(s ∩ ⋃tᵢ) = Σ P(s ∩ tᵢ)` | 對串列歸納，每步用 `p_add` 與交集對聯集的分配律 |
| `ProbSpace.p_total_list_univ` | **全機率公式**：`tᵢ` 兩兩不相交且聯集為全集時 `P(s) = Σ P(s ∩ tᵢ)` | `s = s ∩ univ` 後套 `p_total_list` |
| `listSum_filter_le` | 非負函式，過濾後總和 ≤ 原總和 | 對串列歸納 |
| `mem_setFilter_iff` | 過濾結果中的元素屬於原串列且滿足條件 | 對串列歸納 |
| `listSum_ge_mul_const` | 每個元素 ≥ c ⇒ 總和 ≥ 長度 × c | 對串列歸納，`add_le_add` |
| `le_div_iff_mul_le` | `c > 0` 時 `a ≤ b/c ↔ a·c ≤ b` | 兩方向各乘 `c` 或 `1/c` |
| `listSum_map_add` / `listSum_map_const_mul` | 總和的可加性與常數倍 | 對串列歸納，`grind` 或分配律 |
| `expectation_add` | `E[f + g] = E[f] + E[g]` | 展開成總和 × 長度倒數，用分配律 |
| `expectation_const_mul` | `E[c·f] = c·E[f]` | 同上，用結合律 |
| `chebyshev` | `P((X − μ)² ≥ c) ≤ Var X / c` | 直接套 `markov` |
| `mean_add_const` | 平均數平移：`mean(x + c) = mean x + c` | 拆總和，常數項總和是 `n·c`，再除以 n |
| `mean_map_mul` / `mean_const_mul` | `mean(k·f(x)) = k·mean(f(x))`；`mean(c·x) = c·mean x` | 總和的常數倍 |
| `variance_add_const` | `Var(X + c) = Var(X)` | `mean_add_const` 後逐點 `(x+c) − (μ+c) = x − μ` |
| `variance_const_mul` | `Var(cX) = c²·Var(X)` | `mean_const_mul` 後逐點 `(cx − cμ)² = c²(x − μ)²`，`grind` |
| `natCast_eq_nsmul` | `natCast m = m·1`（`nsmul` 寫法） | 對 m 歸納 |
| `binomPmf_nonneg` | `0 ≤ p ≤ 1` ⇒ 二項機率非負 | 組合數、`pᵏ`、`(1−p)ⁿ⁻ᵏ` 都非負 |
| `binomPmf_sum` | 二項機率總和為 1 | 二項式定理 `binomial` 反向改寫，`p + (1 − p) = 1` |
| `binom_mean` | `Σ k·P(X=k) = np` | 第 6 章的 `sum_nsmul_term`（吸收恆等式） |
| `natCast_sq_eq` | `natCast (k(k−1)) + k = k·k` | 對 k 分 0 與 k+1 |
| `binom_fact2` | `Σ k(k−1)·P(X=k) = n(n−1)p²` | 第 6 章的 `sum_nsmul2_term`，n = 0、1 單獨處理 |
| `sumRange_le` / `sumRange_nonneg` | 逐項 ≤ ⇒ 總和 ≤；逐項 ≥ 0 ⇒ 總和 ≥ 0 | 對項數歸納 |
| `binom_chebyshev` | `c²·P(|X − np| ≥ c) ≤ np(1 − p)` | 把右邊換成 `binom_var` 的總和，逐項比較：偏差 ≥ c 的項有 `c² ≤ d²`，其餘項左邊是 0 |
| `weak_lln` | `N·ε²·P(|X/N − p| ≥ ε) ≤ p(1 − p)` | `binom_chebyshev` 取 `c = Nε` 再除以 N |

## 本章值得注意的 Lean 寫法

- **`open scoped Classical`**：打開古典邏輯的「每個命題都可判定」實例，於是可以對任意命題寫 `if s x then … else …`。代價是用到它的定義必須標 `noncomputable`。`open scoped Classical in` 則只對緊接著的那一個宣告生效。
- **`def … : ProbSpace α where P := … p_nonneg := …`**：用 `where` 逐欄填出一個型別類別的值（實例）。前面的 `set_option warn.classDefReducibility false in` 只是關掉一個「用 `def` 而不是 `instance` 定義類別值」的警告，對數學內容沒有影響。
- **`ite_eq_left h` / `ite_eq_right h`**：本庫的小引理，已知條件成立（或不成立）時，把 `if c then a else b` 改寫成 `a`（或 `b`）。本章大量配合 `by_cases`、`cases em (s y)`（排中律）使用。
- **`cases h with | intro x hx => …`**：拆開「存在」命題，取出見證 `x` 與性質 `hx`（相當於 `obtain ⟨x, hx⟩ := h`）。
- **`cases hx.left with | head => … | tail _ hy' => …`**：`x ∈ y :: ys` 的證明只有兩種：`x` 就是頭（`head`），或 `x` 在尾巴裡（`tail`）。這是對「串列成員關係」本身做分類。
- **`show …`**：把目標換成一個「定義上相等」的寫法，常用來把 `uniform`、`expectation`、`mean` 這些定義展開成可以 `rw` 的形式。
- **`generalize natCast k - natCast n * p = d`**（`binom_chebyshev`）：把一個複雜的式子整個換成新變數 `d`，讓後面的推理只需關心「某個實數 d」，簡化目標。
- **`match n with | 0 => … | 1 => … | m + 2 => …`**（`binom_fact2`）：直接對自然數分三種情況，因為 `sum_nsmul2_term` 只對 `n + 2` 形式成立。
- **`split`**：目標裡有 `if … then … else …` 時，把它拆成條件成立與不成立兩個子目標。
- **`let K := …`**：在證明中給一個式子取名字，之後的敘述可以直接寫 `K`。
- **`unfold devProb at e1 ⊢`**：在假設 `e1` 與目標（`⊢`）裡同時展開定義 `devProb`。
- **`rwa [...] at h`**：`rw` 完之後立刻用 `h`（等同 `rw … at h; exact h`，更精確地說是 `assumption`）收尾。
- **`grind` 搭配事先準備的等式**：`have := natCast_sq_eq k; grind`。`grind` 不懂自然數截斷減法轉成實數的規則，先餵給它一條關鍵等式，它就能完成剩下的環運算。

## 小結

本章用最樸素的「數數再除以總數」做出了機率公理的具體模型，並在上面建立期望值、Markov、Chebyshev 這套基本工具；接著用第 6 章的二項式定理與吸收恆等式算出二項分布的期望值 `np` 與變異數 `np(1 − p)`，最後一路推到伯努利的弱大數法則。第 163 章（`ProbStat`）只是把 `Prob`、`Stats` 與本章打包匯入；第 164 章（`Weierstrass`）則會直接用本章的 `binomPmf`、`binom_var`、`binomPmf_sum`、`binomPmf_nonneg` 等結果，以 Bernstein 多項式證明 Weierstrass 逼近定理。
