# 第 109 章　LebesgueAdd：Lebesgue 積分（三）——加法性

> 原始檔：`Minilib/LebesgueAdd.lean`（約 398 行）　依賴：`MCT`（第 107 章）、`LayerCount`（第 108 章）　新增公理：無

## 本章重點

本章證明 Lebesgue 積分的**加法性**：

```
∫ f = I、∫ g = J（f, g ≥ 0 可測，f + g 也可測） ⇒ ∫ (f + g) = I + J
```

這是招牌定理 **`hasLInt_add`**。聽起來理所當然，但在「沿 y 軸切片」的定義下並不好證：`f + g` 的上水平集 `{f + g > c}` 跟 `{f > a}`、`{g > b}` 沒有簡單的關係。本章的策略是用兩個不等式把 `L n (f + g)` 夾住：

- **上界方向**（`add_upper`）：`L n f + L n g ≤ L (n+1) (f + g)`。
- **下界方向**（`add_lower`）：`L n (f + g) ≤ 2⁻ⁿ μ(Ω) + L n f + L n g + 2ⁿ(μ{f > 2ⁿ} + μ{g > 2ⁿ})`，多出來的誤差項在 `n → ∞` 時趨於 0。

兩個方向都靠第 108 章的**分層計數恆等式** `layer_count` 把「`f` 的層 + `g` 的層」重新整理成「覆蓋次數的層」。

## 數學背景

### 1. 每個點的「層級數」

固定刻度 `t = 2⁻ⁿ`。對一個值 `v`，定義

```
lev(v) = #{ k < 4ⁿ : (k+1)·t < v }
```

也就是「`v` 嚴格超過了幾個刻度線 `t, 2t, 3t, …, 4ⁿt`」。對 `v ≥ 0`，`lev(v)·t` 是 `v` 往下取到刻度的近似值（略小於 `v`）。關鍵性質（`lev_spec`）：

- 若 `lev(v) ≥ 1`，則 `lev(v)·t < v`（嚴格在下面）；
- 若 `lev(v) < 4ⁿ`（沒有超過最高刻度 `2ⁿ`），則 `v ≤ (lev(v) + 1)·t`（不會差超過一格）。

### 2. 把 `L n f + L n g` 寫成一個集合族

第 106 章的分層和是 `L n f = t · Σ_{k<4ⁿ} μ{f > (k+1)t}`。把 `f` 的 `4ⁿ` 個上水平集和 `g` 的 `4ⁿ` 個上水平集接成一列共 `2·4ⁿ` 個集合（`famA`）：

```
L n f + L n g = t · Σ_{k < 2·4ⁿ} μ(famA k)
```

這個集合族的「覆蓋次數」是 `N(x) = lev(f x) + lev(g x)`（`famA_cnt`）。第 108 章的 `layer_count` 給出

```
L n f + L n g = t · Σ_{j < 2·4ⁿ} μ{ N > j }
```

現在問題變成：比較 `{N > j}` 和 `{f + g > 某高度}`。

### 3. 上界：`{N > j} ⊆ {f + g > (j+1)t}`

若 `N(x) = a + b > j`，其中 `a = lev(f x)`、`b = lev(g x)`，則 `a·t ≤ f(x)`、`b·t ≤ g(x)`，而且 `a, b` 至少一個 ≥ 1，那一個的不等式是嚴格的。所以 `(j+1)t ≤ (a+b)t < f(x) + g(x)`。於是

```
L n f + L n g ≤ t · Σ_{j<2·4ⁿ} μ{f + g > (j+1)t}
```

右邊是「刻度 `t`、但層數加倍（高度到 `2·2ⁿ`）」的分層和。把 `L (n+1) (f+g)`（刻度 `t/2`，`4·4ⁿ` 層）兩兩配對，就會 ≥ 右邊（`L_double`）。

### 4. 下界：`{f + g > (i+2)t} ⊆ {N > i} ∪ {f > 2ⁿ} ∪ {g > 2ⁿ}`

若 `x` 不在 `{f > 2ⁿ} ∪ {g > 2ⁿ}`，則 `lev(f x) < 4ⁿ`、`lev(g x) < 4ⁿ`，所以 `f(x) ≤ (a+1)t`、`g(x) ≤ (b+1)t`。若 `f(x) + g(x) > (i+2)t`，則 `(i+2)t < (a+b+2)t`，即 `i < a + b = N(x)`。

把 `L n (f+g)` 的第 0 項（≤ `t·μ(Ω)`）拆出來，其餘 `4ⁿ − 1` 項逐項用上面的包含關係與測度的次可加性，得到

```
L n (f+g) ≤ t·μ(Ω) + (L n f + L n g) + 2ⁿ·(μ{f > 2ⁿ} + μ{g > 2ⁿ})
```

### 5. 誤差項為什麼趨於 0

- `t·μ(Ω) = 2⁻ⁿ·μ(Ω) → 0`。
- **尾項** `2ⁿ·μ{f > 2ⁿ}`：直覺上這是「`f` 超過 `2ⁿ` 的部分」的粗略估計，當 `∫ f` 有限時應該趨於 0。本章用一個巧妙的估計（`L_tail`）：
  ```
  2ⁿ⁺¹·μ{h > 2ⁿ⁺¹} ≤ 2·(L (n+1) h − L n h)
  ```
  因為 `L (n+1) h` 的後半段（高度 `2ⁿ` 到 `2ⁿ⁺¹` 的 `2·4ⁿ` 層）每層至少是 `2⁻⁽ⁿ⁺¹⁾·μ{h > 2ⁿ⁺¹}`，而前半段 ≥ `L n h`。由於 `L n h` 收斂，相鄰兩項的差趨於 0。
- 另外用 **Markov 型不等式**（`markov_L`）`2ⁿ·μ{f > 2ⁿ} ≤ L n f ≤ I` 先證 `L n (f+g)` 有界，以保證 `∫(f+g)` 存在。

### 6. 收尾

設 `∫(f+g) = K`。由上界：`L n f + L n g ≤ L(n+1)(f+g) ≤ K`，取極限得 `I + J ≤ K`。由下界（在 `n+1` 處）加尾項估計：`L(n+1)(f+g) ≤`（一個收斂到 `I + J` 的數列），取極限得 `K ≤ I + J`。

## 定義與符號

```lean
attribute [local instance] Classical.propDecidable

variable {α : Type} {M : SigmaAlgebra α} (m : FiniteMeasure M)

/-- `#{k < K : (k + 1)t < v}`。 -/
noncomputable def lev (v t : Real) : Nat → Nat
  | 0 => 0
  | K + 1 => lev v t K + (if natCast (K + 1) * t < v then 1 else 0)
```

- `lev v t K`：在刻度線 `t, 2t, …, K·t` 之中，有幾條**嚴格低於** `v`。遞迴地每多看一條線 `(K+1)·t`，若它 `< v` 就加 1。
- 跟第 108 章的 `cnt` 結構完全一樣；事實上 `cnt_above` 證明了：對集合族 `Aₖ = {f > (k+1)t}`，`cnt A K x = lev (f x) t K`。

```lean
/-- 集合族 `({f > (k+1)2⁻ⁿ})_{k<4ⁿ} ++ ({g > (k+1)2⁻ⁿ})_{k<4ⁿ}`。 -/
def famA (f g : α → Real) (n : Nat) (k : Nat) : Set α :=
  if k < 4 ^ n then above f (natCast (k + 1) * dy n) else above g (natCast (k - 4 ^ n + 1) * dy n)
```

- `famA f g n k`：前 `4ⁿ` 個（`k < 4ⁿ`）是 `f` 的上水平集；之後的是 `g` 的上水平集（索引平移 `k − 4ⁿ`）。
- `dy n = 2⁻ⁿ`、`above f c = {f > c}`、`p2 n = 2ⁿ`，都在第 106 章定義。

## 招牌定理精講

### 定理：`hasLInt_add`

- **Lean 敘述**：

```lean
/-- **Lebesgue 積分的加法性**。 -/
theorem hasLInt_add {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g)
    (hfg : Measurable M (fun x => f x + g x)) (h0f : ∀ x, 0 ≤ f x) (h0g : ∀ x, 0 ≤ g x)
    {I J : Real} (hI : HasLInt m f I) (hJ : HasLInt m g J) : HasLInt m (fun x => f x + g x) (I + J) := by
```

- **白話翻譯**：
  - `hf`、`hg`：`f`、`g` 可測；`hfg`：`f + g` 也可測（「可測函數相加仍可測」要到第 110 章才證，所以這裡先當假設）。
  - `h0f`、`h0g`：`f`、`g` 處處非負。
  - `hI`、`hJ`：`∫ f = I`、`∫ g = J`。
  - 結論：`∫ (f + g) = I + J`。

- **證明思路**：見「數學背景」第 5、6 點：先證 `L n (f+g)` 有界所以積分 `K` 存在；再證 `I + J ≤ K` 與 `K ≤ I + J`。

- **Lean 證明逐段解說**：

```lean
  have hu := m.nonneg _ M.univ_meas
  have bdd : ∀ n, L m n (fun x => f x + g x) ≤ m.μ univ + (1 + 1) * (I + J) := fun n => by
    have a := add_lower m hf hg hfg h0f h0g n
    have b1 := markov_L m hf n; have b2 := markov_L m hg n
    have c1 := L_le_int m hf hI n; have c2 := L_le_int m hg hJ n
    have d := mul_le_mul_right (dy_le_one n) hu
    grind
  obtain ⟨K, hK, _⟩ := hasLInt_of_bdd m hfg bdd
```

  **有界 ⇒ 積分存在。** 收集幾個不等式後交給 `grind`：
  - `a`：下界估計 `L n (f+g) ≤ dy·μ(Ω) + (L n f + L n g) + 2ⁿ(μSf + μSg)`；
  - `b1`、`b2`：Markov 型 `2ⁿ·μ{f > 2ⁿ} ≤ L n f`（`g` 同理）；
  - `c1`、`c2`：`L n f ≤ I`、`L n g ≤ J`；
  - `d`：`dy n ≤ 1` 所以 `dy·μ(Ω) ≤ μ(Ω)`。
  合起來 `L n (f+g) ≤ μ(Ω) + 2(I + J)`。然後用第 106 章的 `hasLInt_of_bdd` 得到 `∫(f+g) = K`。

```lean
  have up : I + J ≤ K := lim_le_of_le (fun n => le_trans _ _ _ (add_upper m hf hg hfg h0f h0g n) (L_le_int m hfg hK (n + 1)))
    (seq_add hI hJ)
```

  **`I + J ≤ K`。** 對每個 `n`：`L n f + L n g ≤ L (n+1)(f+g) ≤ K`。數列 `L n f + L n g` 收斂到 `I + J`（`seq_add`），所以極限 `I + J ≤ K`。

```lean
  have lo : K ≤ I + J := by
    refine lim_le_lim (a := fun n => L m (n + 1) (fun x => f x + g x))
      (b := fun n => dy (n + 1) * m.μ univ + (L m (n + 1) f + L m (n + 1) g)
        + ((1 + 1) * (L m (n + 1) f - L m n f) + (1 + 1) * (L m (n + 1) g - L m n g))) (fun n => ?_) (seq_shift hK) ?_
    · have a := add_lower m hf hg hfg h0f h0g (n + 1)
      have b1 := L_tail m hf n; have b2 := L_tail m hg n
      grind
```

  **`K ≤ I + J`。** 用 `lim_le_lim`（本章引理：`aₙ ≤ bₙ`、`aₙ → A`、`bₙ → B` ⇒ `A ≤ B`），其中
  - `aₙ = L (n+1) (f+g)`，收斂到 `K`（`seq_shift hK`：數列往後平移一格極限不變）；
  - `bₙ = dy(n+1)·μ(Ω) + L(n+1)f + L(n+1)g + 2(L(n+1)f − L n f) + 2(L(n+1)g − L n g)`。
  
  `refine` 留下兩個目標 `?_`。第一個是 `aₙ ≤ bₙ`：在 `n+1` 處用 `add_lower`，再用 `L_tail` 把尾項 `2ⁿ⁺¹μ{f > 2ⁿ⁺¹}` 換成 `2(L(n+1)f − L n f)`，`grind` 完成。

```lean
    · have hdy : SeqTendsTo (fun n => dy (n + 1) * m.μ univ) (0 * m.μ univ) := by
        -- …（省略：由 dy_tendsTo 平移、乘常數）
      have hf1 := seq_shift hI; have hg1 := seq_shift hJ
      have df := seq_const_mul (1 + 1) (seq_add hf1 (seq_neg hI))
      have dg := seq_const_mul (1 + 1) (seq_add hg1 (seq_neg hJ))
      have tot := seq_add (seq_add hdy (seq_add hf1 hg1)) (seq_add df dg)
      intro ε hε; obtain ⟨N, hN⟩ := tot ε hε
      exact ⟨N, fun n hn => by have := hN n hn; simp only at this ⊢; grind⟩
  rw [show I + J = K from LinearOrderedField.le_antisymm _ _ up lo]; exact hK
```

  第二個目標是 `bₙ → I + J`。用數列極限的代數（第 17 章）一塊一塊組：
  - `dy(n+1)·μ(Ω) → 0·μ(Ω)`；
  - `L(n+1)f → I`、`L(n+1)g → J`；
  - `2(L(n+1)f − L n f) → 2(I − I)`（`seq_neg` 是負號、`seq_add` 相加、`seq_const_mul` 乘常數），`g` 同理。
  - `tot` 把它們全部加起來，極限是 `0·μ(Ω) + (I + J) + (2(I + −I) + 2(J + −J))`。最後展開收斂定義，用 `grind` 說明這個極限其實就是 `I + J`（`simp only` 把 `fun n => …` 套用後的形式 β-化簡，讓 `grind` 看得懂）。
  
  最後 `le_antisymm` 得 `I + J = K`，目標就是 `hK`。

### 定理：`add_upper`

- **Lean 敘述**：

```lean
/-- **上界**：`Lₙ f + Lₙ g ≤ Lₙ₊₁(f + g)`。 -/
theorem add_upper {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g)
    (hfg : Measurable M (fun x => f x + g x)) (h0f : ∀ x, 0 ≤ f x) (h0g : ∀ x, 0 ≤ g x) (n : Nat) :
    L m n f + L m n g ≤ L m (n + 1) (fun x => f x + g x) := by
```

- **白話翻譯**：在與 `hasLInt_add` 相同的假設下，`f` 和 `g` 的第 `n` 階分層和相加，不超過 `f + g` 的第 `n+1` 階分層和。

- **證明思路**：數學背景第 2、3 點：
  1. `L n f + L n g = t·Σ_{j<2·4ⁿ} μ{N > j}`（`famA_sum` + `layer_count`）。
  2. `{N > j} ⊆ {f+g > (j+1)t}`，逐項比較。
  3. `t·Σ_{j<2·4ⁿ} μ{f+g > (j+1)t} ≤ L(n+1)(f+g)`（`L_double`）。

- **Lean 證明逐段解說**：

```lean
  have hdy := dy_pos n
  have e0 : L m n f + L m n g = dy n * partialSum (fun k => m.μ (famA f g n k)) (4 ^ n + 4 ^ n) := by
    rw [L_eq, L_eq, famA_sum]; grind
  rw [e0, layer_count m (famA_meas hf hg n)]
  refine le_trans _ _ _ ?_ (L_double m hfg n)
  rw [← partialSum_cmul]
```

  - `L_eq`：`L n f = dy n · Σ μ{f > (k+1)dy}`，把公因數 `dy n` 提出來。`famA_sum`：`famA` 前 `2·4ⁿ` 個集合的測度和 = `f` 部分的和 + `g` 部分的和。合起來得 `e0`。
  - `layer_count`（第 108 章）把 `Σ μ(famA k)` 換成 `Σ μ(gtS (famA f g n) (2·4ⁿ) j)`，即 `Σ μ{N > j}`。
  - `refine le_trans _ _ _ ?_ (L_double m hfg n)`：目標的右半段交給 `L_double`，剩下「`dy·Σ μ{N > j} ≤ Σ dy·μ{f+g > (j+1)dy}`」。`partialSum_cmul` 把 `dy` 乘回每一項。

```lean
  refine partialSum_le (fun j => mul_le_mul_left (m.mono (gtS_meas (famA_meas hf hg n) _ _) (hfg _) (fun x hx => ?_)) _
    (le_of_lt hdy)) _
  have hx' : j < cnt (famA f g n) (4 ^ n + 4 ^ n) x := hx
  rw [famA_cnt] at hx'
  show natCast (j + 1) * dy n < f x + g x
```

  逐項比較：`partialSum_le` → `mul_le_mul_left`（乘以正數 `dy`）→ `m.mono`（測度單調），最終只需證集合包含：對 `x ∈ {N > j}`，證 `(j+1)·dy < f x + g x`。`famA_cnt` 把覆蓋次數換成 `lev(f x) + lev(g x)`。

```lean
  have l1 := lev_lower hdy (h0f x) (4 ^ n)
  have l2 := lev_lower hdy (h0g x) (4 ^ n)
  have hle := mul_le_mul_right (natCast_le_natCast (show j + 1 ≤ lev (f x) (dy n) (4 ^ n) + lev (g x) (dy n) (4 ^ n) by omega))
    (le_of_lt hdy)
  rw [natCast_add (lev (f x) (dy n) (4 ^ n))] at hle
  have s1 : 1 ≤ lev (f x) (dy n) (4 ^ n) ∨ 1 ≤ lev (g x) (dy n) (4 ^ n) := by omega
  generalize hJ : (natCast (j + 1) : Real) = J at hle ⊢
  rcases s1 with h | h
  · have := (lev_spec hdy (4 ^ n) (v := f x)).1 h
    generalize (natCast (lev (f x) (dy n) (4 ^ n)) : Real) = A at *
    generalize (natCast (lev (g x) (dy n) (4 ^ n)) : Real) = B at *
    grind
  · -- …（對稱情況，省略）
```

  - `l1`、`l2`：`lev_lower` 給 `a·t ≤ f(x)`、`b·t ≤ g(x)`（因為 `f, g ≥ 0`）。
  - `hle`：`(j+1)·t ≤ (a+b)·t`。
  - `s1`：因為 `a + b > j ≥ 0`，`a`、`b` 至少一個 ≥ 1。分情況後由 `lev_spec` 的第一部分得到嚴格不等式 `a·t < f(x)`（或 `b·t < g(x)`）。
  - 多次 `generalize … at *` 把 `natCast (lev …)` 這種複雜式子在**所有假設與目標**中換成單純的變數 `A`、`B`、`J`，讓 `grind` 只需處理線性不等式 `J·t ≤ (A+B)·t`、`A·t < f`、`B·t ≤ g` ⇒ `J·t < f + g`。

### 定理：`add_lower`

- **Lean 敘述**：

```lean
/-- **下界**。 -/
theorem add_lower {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g)
    (hfg : Measurable M (fun x => f x + g x)) (h0f : ∀ x, 0 ≤ f x) (h0g : ∀ x, 0 ≤ g x) (n : Nat) :
    L m n (fun x => f x + g x) ≤ dy n * m.μ univ + (L m n f + L m n g)
      + p2 n * (m.μ (above f (natCast (4 ^ n) * dy n)) + m.μ (above g (natCast (4 ^ n) * dy n))) := by
```

- **白話翻譯**：`L n (f+g) ≤ 2⁻ⁿ·μ(Ω) + (L n f + L n g) + 2ⁿ·(μ{f > 2ⁿ} + μ{g > 2ⁿ})`。（`natCast (4 ^ n) * dy n` 就是 `4ⁿ·2⁻ⁿ = 2ⁿ`。）

- **證明思路**：數學背景第 4 點。

- **Lean 證明逐段解說**（只貼骨架）：

```lean
  obtain ⟨Sf, hSf⟩ : ∃ S, S = above f (natCast (4 ^ n) * dy n) := ⟨_, rfl⟩
  obtain ⟨Sg, hSg⟩ : ∃ S, S = above g (natCast (4 ^ n) * dy n) := ⟨_, rfl⟩
  rw [← hSf, ← hSg]
```

  替兩個長式子取短名字 `Sf = {f > 2ⁿ}`、`Sg = {g > 2ⁿ}`。技巧是「證明存在一個 `S` 等於它，再用 `obtain` 拆出來」，這樣 `Sf` 就是一個不透明的新變數，`grind` 不會試圖展開它。

```lean
  have incl : ∀ i, above (fun x => f x + g x) (natCast (1 + i + 1) * dy n)
      ⊆ gtS (famA f g n) (4 ^ n + 4 ^ n) i ∪ (Sf ∪ Sg) := fun i x hx => by
    -- …（省略：x ∉ Sf ∪ Sg 時，lev < 4ⁿ，用 lev_spec 的第二部分得
    --   f x ≤ (a+1)t、g x ≤ (b+1)t，再由 lt_of_mul_lt 與 natCast_lt_of 推出 i < a + b）
```

  核心包含關係 `{f+g > (i+2)t} ⊆ {N > i} ∪ Sf ∪ Sg`。若 `x ∈ Sf ∪ Sg` 直接成立；否則用 `lev_spec` 第二部分得到上界，再把實數不等式 `(i+2)t < (a+b+2)t` 先除以 `t`（`lt_of_mul_lt`）、再從實數搬回自然數（`natCast_lt_of`），最後 `omega`。

```lean
  have pt : ∀ i, dy n * m.μ (above (fun x => f x + g x) (natCast (1 + i + 1) * dy n))
      ≤ dy n * m.μ (gtS (famA f g n) (4 ^ n + 4 ^ n) i) + dy n * (m.μ Sf + m.μ Sg) := fun i => by
    -- …（省略：m.mono + 兩次 m.union_le）
  have hsum : L m n (fun x => f x + g x)
      = partialSum (fun j => …) 1 + partialSum (fun i => dy n * m.μ (above (fun x => f x + g x) (natCast (1 + i + 1) * dy n))) (4 ^ n - 1) := by
    unfold L; rw [← partialSum_add_len]; congr 1; omega
```

  - `pt`：由包含關係、測度單調 `m.mono` 與次可加 `m.union_le`（`μ(A ∪ B) ≤ μA + μB`），得逐項估計。
  - `hsum`：把 `L n (f+g)` 拆成「第 0 項」+「其餘 `4ⁿ − 1` 項」（索引平移成 `1 + i`）。

```lean
  have t0 : … ≤ dy n * m.μ univ := …          -- 第 0 項 ≤ t·μ(Ω)
  have t1 := partialSum_le pt (4 ^ n - 1)       -- 其餘各項加總
  rw [partialSum_add, partialSum_const] at t1
  have t2 : partialSum (fun i => dy n * m.μ (gtS (famA f g n) (4 ^ n + 4 ^ n) i)) (4 ^ n - 1) ≤ L m n f + L m n g := …
  have t3 : (natCast (4 ^ n - 1) : Real) * (dy n * (m.μ Sf + m.μ Sg)) ≤ p2 n * (m.μ Sf + m.μ Sg) := …
  rw [hsum]; grind
```

  - `t1` 加總後拆成兩部分：`Σ t·μ{N > i}` 與常數項 `(4ⁿ − 1)·t·(μSf + μSg)`。
  - `t2`：前 `4ⁿ − 1` 項 `t·μ{N > i}` ≤ 全部 `2·4ⁿ` 項 = `L n f + L n g`（又用一次 `layer_count`，多出來的項非負）。
  - `t3`：`(4ⁿ − 1)·t ≤ 4ⁿ·t = 2ⁿ`（`four_dy`）。
  - 最後 `grind` 把 `t0`～`t3` 組起來。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `lev_le` | `lev v t K ≤ K` | 結構遞迴 + `split <;> omega` |
| `natCast_lt_of` | 實數 `natCast a < natCast b` ⇒ 自然數 `a < b` | 反設 `a ≥ b` 得 `natCast b ≤ natCast a` 矛盾 |
| `lev_spec` | `t > 0` 時：`lev ≥ 1 ⇒ lev·t < v`；`lev < K ⇒ v ≤ (lev+1)·t` | 對 `K` 遞迴，分「第 `K+1` 條線是否 `< v`」兩種情況 |
| `cnt_above` | 集合族 `{f > (k+1)t}` 的覆蓋次數 = `lev (f x) t K` | 結構遞迴，兩邊的 `if` 條件定義上相同 |
| `cnt_add_len` | 前 `a+b` 個集合的覆蓋次數 = 前 `a` 個 + 接下來 `b` 個 | 對 `b` 歸納 + `omega` |
| `natCast_one'`、`natCast_four_pow`、`four_dy` | `natCast 1 = 1`；`natCast(4ⁿ) = 2ⁿ·2ⁿ`；`4ⁿ·2⁻ⁿ = 2ⁿ` | 數值計算 |
| `partialSum_cmul` | `Σ c·uₖ = c·Σ uₖ` | 結構遞迴 |
| `partialSum_le_on` | 只在 `k < n` 範圍逐項 ≤，部分和仍 ≤ | 結構遞迴 |
| `markov_L` | **Markov 型**：`2ⁿ·μ{f > 2ⁿ} ≤ L n f` | 每層高度 ≤ `2ⁿ`，所以每項 ≥ `2⁻ⁿ·μ{f > 2ⁿ}`；共 `4ⁿ` 項，`4ⁿ·2⁻ⁿ = 2ⁿ` |
| `pair_le` | 一層（厚 `2⁻ⁿ`）≤ 兩個半層之和 | 同第 106 章 `L_mono_n` 中的 `pair` |
| `L_double` | `2⁻ⁿ·Σ_{k<2·4ⁿ} μ{h > (k+1)2⁻ⁿ} ≤ L (n+1) h` | 把 `L(n+1)` 的前 `2·4ⁿ` 對兩兩配對，用 `pair_le` |
| `L_tail` | **尾項**：`2ⁿ⁺¹·μ{h > 2ⁿ⁺¹} ≤ 2·(L(n+1)h − L n h)` | `L(n+1)` 拆前後兩半：前半 ≥ `L n h`，後半每項 ≥ `2⁻⁽ⁿ⁺¹⁾μ{h > 2ⁿ⁺¹}` |
| `cnt_congr'` | 前 `K` 個集合相同 ⇒ 覆蓋次數相同 | 結構遞迴 |
| `famA_meas` | `famA` 每個集合可測 | `split` 兩種情況 |
| `famA_cnt` | `famA` 前 `2·4ⁿ` 個的覆蓋次數 = `lev(f x) + lev(g x)` | `cnt_add_len` + `cnt_congr'` + `cnt_above` |
| `famA_sum` | `famA` 前 `2·4ⁿ` 個的測度和 = `f` 部分 + `g` 部分 | `partialSum_add_len` + `sumC` |
| `L_eq` | `L n f = dy n · Σ μ{f > (k+1)dy n}` | `partialSum_cmul` |
| `lev_lower` | `v ≥ 0` ⇒ `lev·t ≤ v` | `lev = 0` 時顯然；否則用 `lev_spec` |
| `lt_of_mul_lt` | `t > 0`、`c·t < d·t` ⇒ `c < d` | `le_total` 分情況 + 排中律 |
| `p2_ge_one`、`dy_le_one` | `2ⁿ ≥ 1`、`2⁻ⁿ ≤ 1` | 遞迴；由 `dy·p2 = 1` 推得 |
| `seq_shift` | `uₙ → L` ⇒ `uₙ₊₁ → L` | 同一個 `N` 即可 |
| `lim_le_lim` | `aₙ ≤ bₙ`、`aₙ → A`、`bₙ → B` ⇒ `A ≤ B` | 看 `aₙ − bₙ → A − B` 且每項 ≤ 0 |

## 本章值得注意的 Lean 寫法

- **`generalize e = x at *`**：把式子 `e` 在**所有**假設與目標中換成新變數。本章大量使用，目的是讓 `grind` 不必理會 `natCast (lev (f x) (dy n) (4 ^ n))` 這種長式子的內部結構，只把它當成一個未知實數。
- **`generalize hJ : e = J at …`**：多加一個名字 `hJ`，會同時留下等式 `hJ : e = J`，以便之後需要時還原。
- **`obtain ⟨S, hS⟩ : ∃ S, S = e := ⟨_, rfl⟩`**：為長式子取一個「不透明」的名字（見 `add_lower`）。與 `let` 或 `set` 不同，這樣得到的 `S` 和 `e` 之間只有命題 `hS` 相連，Lean 不會自動展開。
- **`hSf ▸ hf _`**：用等式 `hSf : Sf = above f …` 把 `hf _ : M.meas (above f …)` 改寫成 `M.meas Sf`。
- **`refine le_trans _ _ _ ?_ (L_double m hfg n)`**：先決定好不等式鏈的後半段，前半段留成新目標 `?_`。
- **`refine lim_le_lim (a := …) (b := …) (fun n => ?_) (seq_shift hK) ?_`**：用具名參數指定兩個數列，並留下兩個待證目標，接著用 `·` 分別處理。
- **`(lev_spec hdy (4 ^ n) (v := f x)).1 h`**：`lev_spec` 回傳一個「且」，`.1` 取第一部分；`(v := f x)` 指定隱式參數。
- **`simp only at this ⊢`**（不帶引理）：只做 β-化簡，把 `(fun n => …) n` 套用展開，方便 `grind`。
- **`if_pos hk` / `if_neg …`**：Lean core 引理，在已知條件成立／不成立時把 `if` 化簡成對應分支。

## 小結

本章證明了 `hasLInt_add`：非負可測函數的 Lebesgue 積分具有加法性。手法是用第 108 章的分層計數恆等式，把 `L n f + L n g` 重寫成覆蓋次數的分層和，再從上（`add_upper`）、下（`add_lower` 配合 `markov_L`、`L_tail` 控制尾項）兩側把 `L n (f+g)` 夾到 `I + J`。注意本章把「`f + g` 可測」當作假設；第 110 章（`MeasClosure`）會證明可測函數對加法等運算封閉，並直接 `import` 本章，之後第 111 章的控制收斂定理也建立在這個加法性之上。
