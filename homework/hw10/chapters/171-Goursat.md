# 第 171 章　Goursat：全純函數沿三角形的積分為 0

> 原始檔：`Minilib/Goursat.lean`（約 210 行）　依賴：`GoursatPrep`（第 170 章）　新增公理：無（但透過「柯西序列收斂」間接用到第 12 章 `Real` 的實數完備性公理）

## 本章重點

本章證明複分析的第一個大定理——**Goursat 定理**：若 `f` 在整個複數平面上處處複可微，那麼 `f` 沿**任何三角形**的積分都等於 0。重點在於它**不需要假設導數 `f'` 連續**；教科書上較早的 Cauchy 定理版本需要 `f'` 連續（才能用 Green 定理），Goursat 用「四分法」繞過了這個假設。

招牌定理是 `goursat_core`（只要求 `f` 連續、並且在「套疊三角形收斂到的那一點」可微）與它的直接推論 `goursat`。途中還證明了套疊三角形的頂點收斂（`nest_limit`）與一個常用的收尾引理 `eq_zero_of_le_eps`。這個結果是之後「整函數有原函數」（第 173 章）、圓周積分與平均值性質（第 174、175 章）乃至 Liouville 定理的起點。

## 數學背景

### 名詞

- **複可微**（complex differentiable）：`f` 在 `z` 有導數 `f'(z)`，意思是 `f(w) − f(z) − f'(z)(w − z)` 比 `|w − z|` 小得多（定義在第 158 章 `ComplexDeriv` 的 `HasCDerivAt`）。在本庫中寫成

  ```lean
  def HasCDerivAt (f : Complex → Complex) (z f' : Complex) : Prop :=
    ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w, abs (w - z) < δ → abs (f w - f z - f' * (w - z)) ≤ ε * abs (w - z)
  ```
- **整函數**（entire function）：在整個複數平面處處複可微的函數，例如多項式、`exp`。本章的 `goursat` 就是針對整函數。
- **ML 估計**（ML inequality）：沿一條長度為 `L` 的路徑積分，若被積函數的大小不超過 `M`，則積分的絕對值不超過 `M·L`。本庫的版本（第 169 章 `segInt_ML`）因為實部虛部分開估，多了一個因子 2：`|∫_{[a,b]} f| ≤ 2·M·|b − a|`。
- **柯西序列**（Cauchy sequence）：項與項之間的距離最後會任意小的序列。實數的**完備性**保證柯西序列一定收斂。

### 紙筆證明（四分法）

設 `△₀ = T`，`p₀` 是它的周長，`I = ∫_T f`。

1. **套疊**（第 170 章）：得到 `△₀ ⊃ △₁ ⊃ …`，`|I| ≤ 4ⁿ·|∫_{△ₙ} f|`，周長 `pₙ = p₀ / 2ⁿ`。
2. **收斂到一點**：令 `aₙ` 是 `△ₙ` 的第一個頂點。每一步頂點最多跳 `pₙ`，而 `pₙ` 每次減半，所以 `|aₙ₊ₖ − aₙ| ≤ pₙ + pₙ₊₁ + … ≤ 2pₙ − 2pₙ₊ₖ`。因此 `aₙ` 是柯西序列，收斂到某個 `z₀`，且 `|aₙ − z₀| ≤ 4pₙ`（實部、虛部各 `≤ 2pₙ`）。
3. **線性近似**：`f` 在 `z₀` 可微，所以給定 `ε`，存在 `δ` 使得 `|z − z₀| < δ` 時
   `f(z) = [f(z₀) + f'(z₀)(z − z₀)] + E(z)`，`|E(z)| ≤ ε|z − z₀|`。
   中括號是線性函數，沿三角形積分為 0（第 170 章 `tri_linear`），所以 `∫_{△ₙ} f = ∫_{△ₙ} E`。
4. **估計誤差**：選 `n` 夠大使 `6pₙ < δ`。`△ₙ` 邊上任一點 `z` 離 `aₙ` 不超過 `2pₙ`，離 `z₀` 就不超過 `6pₙ`，所以 `|E(z)| ≤ 6εpₙ`。對三條邊用 ML 估計：`|∫_{△ₙ} E| ≤ 2·6εpₙ·(三邊長之和) = 12εpₙ²`。
5. **合起來**：`|I| ≤ 4ⁿ·12εpₙ² = 12ε(2ⁿpₙ)² = 12εp₀²`。`ε` 可以任意小，所以 `I = 0`。

## 定義與符號

本章沒有新的 `def`、`structure`；沿用第 170 章的 `Tri`、`perim`、`triOf`、`nest`、`pw2`，以及第 168–169 章的 `segInt`、`seg`、`tri`、`CCont`（處處連續）。

值得一提的是證明中出現的「誤差函數」並沒有另外取名字，而是直接寫成 λ 式：

```lean
fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)
```

它就是 `E(z) = f(z) − [f(z₀) + f'(z₀)(z − z₀)]`，只是把線性部分整理成 `常數 + 係數·z` 的形式，以便直接套用 `tri_linear`（`p + q·z`）。

## 招牌定理精講

### 定理：`Minilib.Complex.goursat_core`

- **Lean 敘述**：

```lean
theorem goursat_core {f f' : Complex → Complex} (hf : CCont f) (T : Tri)
    (hd0 : ∀ z0, (∀ n, abs ((nest f T n).a - z0) ≤ (1 + 1 + 1 + 1) * perim (nest f T n)) → HasCDerivAt f z0 (f' z0)) :
    triOf f T = 0 := by
```

- **白話翻譯**：
  - `f` 是複函數，`f'` 是它的（候選）導函數；
  - `hf`：`f` 處處連續；
  - `T`：任意三角形；
  - `hd0`：對任何點 `z0`，只要它滿足「所有套疊三角形的頂點 `aₙ` 都離 `z0` 不超過 `4pₙ`」（也就是 `z0` 是套疊三角形收斂到的那一點），`f` 就在 `z0` 可微且導數是 `f' z0`。

  結論：`f` 沿 `T` 的積分為 0。這個敘述比一般的 Goursat 更強：它只要求在**一個特定的點**可微。這種寫法讓下一章（第 172 章 `GoursatVertex`）可以處理「`f` 在某一點不知道可不可微」的情況。
- **證明思路**：就是上面紙筆證明的第 2–5 步。第 2 步由 `nest_limit` 提供；第 5 步由 `eq_zero_of_le_eps`（「對所有 `ε > 0` 都有 `0 ≤ x ≤ εC`，則 `x = 0`」）收尾。
- **Lean 證明逐段解說**：

**(a) 找極限點、設定收尾框架。**

```lean
  obtain ⟨z0, hz0⟩ := nest_limit hf T
  refine abs_eq_zero (eq_zero_of_le_eps (abs_nonneg _)
    (C := (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * (perim T * perim T))
    (by have := perim_nonneg T; have := mul_nonneg this this; grind) fun ε hε => ?_)
```

- `nest_limit` 給出 `z0` 與 `hz0 : ∀ n, |aₙ − z0| ≤ 4pₙ`。
- 要證 `triOf f T = 0`，先用 `abs_eq_zero` 換成證 `|triOf f T| = 0`，再用 `eq_zero_of_le_eps`，取 `C = 12·p₀²`。這樣剩下的目標（`?_`）就是：對任意 `ε > 0`，`|triOf f T| ≤ ε·C`。

**(b) 用可微性取 `δ`，再取夠深的三角形。**

```lean
  obtain ⟨δ, hδ, hb⟩ := hd0 z0 hz0 ε hε
  obtain ⟨n, hn⟩ := perim_small hf T (c := 1 + 1 + 1 + 1 + 1 + 1) (by grind) hδ
  -- 記號
  obtain ⟨S, hS⟩ : ∃ S, S = nest f T n := ⟨_, rfl⟩
  rw [← hS] at hn
  ...
  obtain ⟨p, hp⟩ : ∃ p, p = perim S := ⟨_, rfl⟩
```

- `hd0 z0 hz0` 是 `HasCDerivAt f z0 (f' z0)`，它本身是個 `∀ ε, 0 < ε → ∃ δ, …` 的命題，所以可以直接餵 `ε hε` 取出 `δ` 與估計 `hb`。
- `perim_small` 取出 `n` 使 `6·pₙ < δ`。
- 接著用 `obtain ⟨S, hS⟩ : ∃ S, S = nest f T n := ⟨_, rfl⟩` 這個小技巧，替 `nest f T n` 取一個短名字 `S`，同樣把 `perim S` 叫做 `p`。之後一連串 `rw [← hS] at …` 把各假設裡的長式子換成短名字，讓 `grind` 比較好處理。

**(c) 把 `f` 拆成「誤差 + 線性」，線性部分積分為 0。**

```lean
  have split : triOf f S = triOf (fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) S := by
    have e : f = fun z => (fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) z + (fun z => (f z0 - f' z0 * z0) + f' z0 * z) z :=
      funext fun z => by grind
    unfold triOf
    conv => lhs; rw [e]
    rw [tri_add hEc hLc, tri_linear]; grind
```

- `e`：函數相等 `f = E + L`，用 `funext`（函數外延性：兩函數在每點相等就相等）逐點用 `grind` 驗證。
- `conv => lhs; rw [e]`：只在等式**左邊**把 `f` 改寫成 `E + L`（若直接 `rw` 會連右邊的 `f` 一起換掉）。
- `tri_add` 把三角形積分拆成 `∫E + ∫L`（需要 `E`、`L` 都連續，即事先證好的 `hEc`、`hLc`），`tri_linear` 把 `∫L` 換成 0。

**(d) 誤差在三角形邊上很小。**

```lean
  have hK : ∀ z, abs (z - S.a) ≤ (1 + 1) * perim S →
      abs (f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) ≤ ε * ((1 + 1 + 1 + 1 + 1 + 1) * p) := fun z hzS => by
    rw [← hp] at hzS
    have t := abs_add (z - S.a) (S.a - z0)
    rw [show z - S.a + (S.a - z0) = z - z0 by grind] at t
    have hzz : abs (z - z0) < δ := by grind
    have := hb z hzz
    rw [show f z - f z0 - f' z0 * (z - z0) = f z + (-(f z0 - f' z0 * z0) + -f' z0 * z) by grind] at this
    have := mul_le_mul_right (show abs (z - z0) ≤ (1 + 1 + 1 + 1 + 1 + 1) * p by grind) (le_of_lt hε)
    grind
```

- 假設 `z` 離 `S.a` 不超過 `2p`。三角不等式 `t`：`|z − z0| ≤ |z − S.a| + |S.a − z0| ≤ 2p + 4p = 6p < δ`。
- 於是可以用可微性 `hb`：`|f z − f z0 − f'(z0)(z − z0)| ≤ ε|z − z0|`；把左邊改寫成 `E(z)` 的形式，再乘上 `|z − z0| ≤ 6p`，得 `|E(z)| ≤ ε·6p`。

**(e) 三條邊各用 ML 估計，加起來。**

```lean
  have b1 := edge_bound hEc (z0 := z0) hK (u := S.a) (v := S.b)
    (by rw [show S.a - S.a = 0 by grind, abs_zero]; exact perim_nonneg S) (by rw [← hp]; exact e1)
  ...
  have hsum : abs (triOf f S) ≤ (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * ε * (p * p) := by
    rw [split]
    unfold triOf tri
    have t1 := abs_add3 (segInt …) (segInt …) (segInt …)
    have hpp : abs (S.b - S.a) + abs (S.c - S.b) + abs (S.a - S.c) = p := by rw [hp]; rfl
    have q := mul_le_mul_right (le_of_eq hpp) (mul_nonneg (le_of_lt hε) hp0)
    grind
```

- `edge_bound`（本章另一個引理）：若 `|E| ≤ K` 在「離 `S.a` 不超過 `2·周長`」的範圍內成立，而線段起點 `u` 離 `S.a` 不超過周長、邊長也不超過周長，則 `|∫_{[u,v]} E| ≤ 2K·|v − u|`。三條邊 `a→b`、`b→c`、`c→a` 各用一次。
- `abs_add3`：`|x + y + z| ≤ |x| + |y| + |z|`。三條邊的界加起來是 `2·6εp·(三邊長和) = 12εp²`。

**(f) 放大回原三角形。**

```lean
  have hpw := mul_nonneg (le_of_lt (pw2_pos n)) (le_of_lt (pw2_pos n))
  have m := mul_le_mul_right hsum hpw
  have e : ε * (pw2 n * p * (pw2 n * p)) = ε * (perim T * perim T) := by rw [h2]
  grind
```

- `h1 : |∫_T| ≤ 4ⁿ·|∫_S|`、`h2 : 2ⁿ·p = p₀`（都來自第 170 章 `nest_spec`）。`m` 把 `hsum` 兩邊乘 `4ⁿ`，`e` 說 `ε(2ⁿp)² = εp₀²`，最後 `grind` 串成 `|∫_T| ≤ ε·12p₀²`。

### 定理：`Minilib.Complex.goursat`

- **Lean 敘述**：

```lean
theorem goursat {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (T : Tri) : triOf f T = 0 :=
```

- **白話翻譯**：若 `f` 在每一點 `z` 都複可微、導數為 `f' z`（即 `f` 是整函數），則對任意三角形 `T`，`∫_T f dz = 0`。
- **證明思路**：處處可微 ⇒ 連續（第 170 章 `ccont_of_deriv`），而且當然在極限點 `z0` 可微，所以 `goursat_core` 的兩個前提都成立。
- **Lean 證明逐段解說**：

```lean
  goursat_core (ccont_of_deriv hd) T (fun z0 _ => hd z0)
```

一行解決：`ccont_of_deriv hd` 提供連續性；`fun z0 _ => hd z0` 提供 `hd0`——不管 `z0` 是否滿足「是極限點」那個條件（用 `_` 忽略），都直接回傳 `hd z0`。這是**項模式**（term mode）證明：沒有 `by`，直接寫出證明物件。

### 定理：`Minilib.Complex.nest_limit`

- **Lean 敘述**：

```lean
theorem nest_limit {f : Complex → Complex} (hf : CCont f) (T : Tri) :
    ∃ z0 : Complex, ∀ n, abs ((nest f T n).a - z0) ≤ (1 + 1 + 1 + 1) * perim (nest f T n) := by
```

- **白話翻譯**：對連續函數 `f` 與三角形 `T`，存在一個複數 `z0`，使得每個套疊三角形 `△ₙ` 的頂點 `aₙ` 都離 `z0` 不超過 `4·pₙ`。
- **證明思路**：本庫的完備性定理 `tendsTo_of_cauchy`（第 17 章）是針對**實數**序列的，所以分別處理實部和虛部。對任何「1-Lipschitz」的實值函數 `g`（`|g z − g w| ≤ |z − w|`，例如取實部、取虛部）：
  1. `g(aₙ)` 是柯西序列：`n, m ≥ N` 時 `|g(aₘ) − g(aₙ)| ≤ |g(aₘ) − g(a_N)| + |g(a_N) − g(aₙ)| ≤ 2p_N + 2p_N`，用 `perim_small` 讓 `4p_N < ε`。
  2. 由完備性，`g(aₙ)` 收斂到某個 `x`。
  3. 固定 `n`，序列 `k ↦ g(aₙ₊ₖ) − g(aₙ)` 收斂到 `x − g(aₙ)`，而每一項的絕對值都 `≤ 2pₙ`，所以極限也 `≤ 2pₙ`。
  最後取 `z0 = x + yi`，`|aₙ − z0| ≤ |實部差| + |虛部差| ≤ 4pₙ`。
- **Lean 證明逐段解說**：

```lean
  have key : ∀ (g : Complex → Real), (∀ z w, LinearOrderedField.abs (g z - g w) ≤ abs (z - w)) →
      ∃ x, ∀ n, LinearOrderedField.abs (g (nest f T n).a - x) ≤ (1 + 1) * perim (nest f T n) := fun g hg => by
    have hcau : IsCauchy (fun n => g (nest f T n).a) := fun ε hε => by
      obtain ⟨N, hN⟩ := perim_small hf T (c := 1 + 1 + 1 + 1) (by grind) hε
      refine ⟨N, fun m n hm hn => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      -- …（省略：兩次 nest_cauchy 加三角不等式）
      grind
```

- `key` 是一個「區域引理」：在證明內部先證一個對所有 `g` 成立的敘述，後面對實部、虛部各用一次。注意 `LinearOrderedField.abs` 是**實數**絕對值，而單獨的 `abs` 是**複數**模長，兩者是不同函式。
- `hcau` 證柯西性。`Nat.exists_eq_add_of_le hm` 把 `N ≤ m` 換成「存在 `k` 使 `m = N + k`」，`obtain ⟨k, rfl⟩` 直接把 `m` 代換成 `N + k`，這樣才能用 `nest_cauchy hf T N k`。

```lean
    obtain ⟨x, hx⟩ := tendsTo_of_cauchy hcau
    refine ⟨x, fun n => ?_⟩
    have ht : SeqTendsTo (fun k => g (nest f T (n + k)).a - g (nest f T n).a) (x - g (nest f T n).a) := …
    have hb := abs_le_of_tendsTo ht (fun k => …)
    rw [abs_sub_comm'] at hb; exact hb
```

- `tendsTo_of_cauchy`：實數柯西序列收斂（完備性在這裡用到）。
- `ht`：平移後的序列收斂；`abs_le_of_tendsTo`（第 57 章 `Integral`）：若每項的絕對值都 `≤ K`，極限的絕對值也 `≤ K`。

```lean
  obtain ⟨x, hx⟩ := key (fun z => z.re) (fun z w => abs_re_sub_le z w)
  obtain ⟨y, hy⟩ := key (fun z => z.im) (fun z w => abs_im_sub_le z w)
  refine ⟨⟨x, y⟩, fun n => ?_⟩
  have := abs_le_re_im ((nest f T n).a - ⟨x, y⟩)
  -- …（省略）
  rw [e1, e2] at this; grind
```

- 對實部、虛部各套一次 `key`，組成複數 `⟨x, y⟩`；`abs_le_re_im`（第 166 章 `PolyEst`）：`|z| ≤ |Re z| + |Im z|`，兩個 `2pₙ` 相加得 `4pₙ`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `nest_cauchy` | `|aₙ₊ₖ − aₙ| ≤ 2pₙ − 2pₙ₊ₖ` | 對 `k` 遞迴：每多走一步，頂點最多跳 `pₙ₊ₖ = 2pₙ₊ₖ − 2pₙ₊ₖ₊₁`（`nest_jump`），三角不等式累加 |
| `perim_anti` | 周長遞減：`pₙ₊ₖ ≤ pₙ` | 由 `nest_cauchy` 左邊 `≥ 0` 直接得到 |
| `perim_small` | 對任意 `c ≥ 0`、`ε > 0`，存在 `N` 使 `c·p_N < ε` | 阿基米德性質取 `N > c·p₀/ε`，配合 `N ≤ 2ᴺ` 與 `2ᴺ·p_N = p₀`；嚴格不等號分 `≤` 與 `≠` 兩部分證 |
| `eq_zero_of_le_eps` | 若 `x ≥ 0`、`C ≥ 0` 且對所有 `ε > 0` 都有 `x ≤ εC`，則 `x = 0` | 反證：若 `x > 0`，取 `ε = x/(C + 1)` 得 `x ≤ xC/(C+1) < x`，矛盾 |
| `edge_bound` | 邊上的 ML 估計：`|E| ≤ K` ⇒ `|∫_{[u,v]} E| ≤ 2K·|v − u|` | 第 169 章 `segInt_ML` 加上第 170 章 `seg_near`（邊上的點離 `S.a` 不超過 `2·周長`） |
| `ccont_add` | 兩個連續函數的和是連續函數 | 標準 `ε/2` 論證：取 `η = ε/2`、`δ = min(δ₁, δ₂)` |

## 本章值得注意的 Lean 寫法

- **把可微性當函數用**：`HasCDerivAt f z0 d` 的定義是 `∀ ε, 0 < ε → ∃ δ, …`，所以 `hd0 z0 hz0 ε hε` 可以一路把參數「餵」進去，最後得到 `∃ δ, …`，再用 `obtain` 拆開。
- **用 `obtain ⟨S, hS⟩ : ∃ S, S = 長式子 := ⟨_, rfl⟩` 取別名**：這是一個常見技巧，引入一個新變數 `S` 與等式 `hS`，然後 `rw [← hS] at …` 把長式子替換掉，讓後續的自動化（`grind`）看到的是簡單的變數而不是複雜的式子。
- **`conv => lhs; rw [e]`**：`conv`（conversion）模式可以指定只改寫目標的某一部分；`lhs` 表示「等號左邊」。
- **`funext fun z => by grind`**：`funext` 是函數外延性，證明兩個函數相等只需要證明它們在每一點的值相等。
- **`obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm`**：在模式中寫 `rfl`，代表「拿到等式 `m = N + k` 後立刻把 `m` 全部替換掉」，省去手動 `subst`。
- **嚴格不等號 `<` 的定義**：本庫在第 4 章（`Order`）把 `a < b` 定義為 `a ≤ b ∧ a ≠ b`。所以在 `perim_small` 中可以看到 `hε.2 e.symm`（取出 `0 ≠ ε`）以及最後 `exact ⟨h, e⟩`（分別給出 `≤` 和 `≠` 來組成 `<`）。
- **`em`**：排中律 `p ∨ ¬p`，是本庫在第 2 章（`Logic`）宣告的公理。`rcases em (x = 0) with e | e` 分成兩個情況。
- **具名引數 `(c := 1 + 1 + 1 + 1 + 1 + 1)`、`(C := …)`、`(z0 := z0)`**：直接指定隱式參數，避免 Lean 推不出來或推錯。
- **項模式證明**：`goursat` 整個證明沒有 `by`，直接是一個函數呼叫運算式。

## 小結

本章完成了 Goursat 定理：`goursat_core` 把第 170 章的套疊三角形、極限點 `z0` 的存在（`nest_limit`，用到實數完備性）、`z0` 處的線性近似與 ML 估計組合起來，證明 `|∫_T f| ≤ 12εp₀²` 對所有 `ε` 成立，從而積分為 0。`goursat` 是處處可微版本的推論。第 172 章（`GoursatVertex`）直接 `import Minilib.Goursat`，利用 `goursat_core` 只需「在極限點可微」這個較弱前提，處理在某個頂點可能不可微的情況，為第 173 章（`CPrimitive`）建構原函數做準備。
