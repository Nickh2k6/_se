# 第 106 章　LebesgueInt：Lebesgue 積分（一）——可測函數與分層和

> 原始檔：`Minilib/LebesgueInt.lean`（約 213 行）　依賴：`MeasureCont`（第 105 章）　新增公理：無（只用到實數完備性，那是 `Real` 本身就有的性質）

## 本章重點

這一章正式開始蓋 **Lebesgue 積分**（勒貝格積分，一種「橫著切」而不是「直著切」的積分方式）。結論先講：

- 定義了**可測函數** `Measurable`：每個「上水平集」`{x | f x > c}` 都是可測集。
- 定義了**分層和** `L m n f = Σ_{k < 4ⁿ} 2⁻ⁿ · μ{f > (k+1)·2⁻ⁿ}`，它是 `∫ f dμ` 的第 `n` 階近似。
- 招牌定理 **`L_mono_n`**：分層和隨 `n` 遞增（刻度切細，近似值只會變大）。
- 招牌定理 **`hasLInt_of_bdd`**：只要分層和有上界，就存在極限 `I`，這個 `I` 就定義成 Lebesgue 積分（`HasLInt m f I`）。
- 附帶證明 `dy_tendsTo`：刻度 `2⁻ⁿ → 0`。

之後的單調收斂定理（第 107 章）、積分的線性（第 109 章）、控制收斂定理（第 111 章）全部建立在這裡的 `L` 與 `HasLInt` 上。

## 數學背景

### Riemann 積分 vs. Lebesgue 積分

微積分課學的 Riemann 積分是把 **x 軸（定義域）** 切成小段，在每段上用長方形近似面積。Lebesgue 的想法則是把 **y 軸（值域）** 切成小段：

> 「函數值超過 `t` 的那些點」組成的集合 `{f > t}`，量一下它有多大（`μ{f > t}`），再把這些大小沿著 `t` 加起來。

這就是所謂的「**分層蛋糕公式**」（layer cake formula）：對非負函數 `f`，

```
∫ f dμ = ∫₀^∞ μ{f > t} dt
```

直覺：想像 `f` 的圖形是一座山。把山「水平切片」，高度 `t` 的那一片面積就是 `μ{f > t}`；把每一片的面積乘上片的厚度 `dt` 加總，就是整座山的體積。

### 本章的離散版本

本章不直接用上面的 `∫₀^∞ dt`（那需要先有 Riemann 積分），而是用**有限和**來近似：

- 刻度（每片的厚度）取 `dy n = 2⁻ⁿ`。
- 高度只算到 `2ⁿ`，所以總共 `2ⁿ / 2⁻ⁿ = 4ⁿ` 片。
- 第 `k` 片（`k = 0, 1, …, 4ⁿ − 1`）的高度取在**上緣** `(k+1)·2⁻ⁿ`。

於是

```
L n f = Σ_{k=0}^{4ⁿ−1} 2⁻ⁿ · μ{ f > (k+1)·2⁻ⁿ }
```

因為 `t ↦ μ{f > t}` 是遞減函數，用每段的右端點取值得到的是**偏小**的近似（類似 Riemann 下和）。當 `n` 變大時：

1. 片切得更細（`2⁻ⁿ` 變一半）——下和會變大；
2. 高度上限 `2ⁿ` 也變大——多算到更高的部分。

兩件事都讓 `L n f` 變大，所以 `L n f` 是**遞增數列**。遞增又有上界的實數列必收斂（單調收斂定理，第 18 章附近 `Sequence` 的 `monotone_convergence`），極限就定義成積分。

### 小例子

設 `μ` 是某個總量為 1 的測度，`f ≡ 1/2`（常數）。
- `n = 0`：`4⁰ = 1` 片，刻度 1。`L 0 f = 1 · μ{f > 1} = 0`。
- `n = 1`：4 片，刻度 1/2。高度 1/2, 1, 3/2, 2。`{f > 1/2} = ∅`，所以 `L 1 f = 0`。
- `n = 2`：16 片，刻度 1/4。只有高度 1/4 那片 `{f > 1/4}` 是全集，`L 2 f = 1/4`。
- `n = 3`：刻度 1/8，高度 1/8、2/8、3/8 三片是全集，`L 3 f = 3/8`。

數列 `0, 0, 1/4, 3/8, 7/16, …` 遞增地逼近 `1/2`，正是 `∫ f dμ` 應有的值。（因為嚴格不等號 `f > t`，高度剛好等於 `1/2` 那片不算，所以永遠差一點點，極限才達到。）

## 定義與符號

本章所有東西都在命名空間 `Minilib.MeasureTheory` 裡，並固定 `{α : Type} {M : SigmaAlgebra α}`：`α` 是底空間，`M` 是 σ-代數（sigma-algebra，一族「可以量大小」的集合，對補集與可數聯集封閉，見第 27 章 `SigmaAlgebra`）。

### 可測函數與上水平集

```lean
/-- 可測函數：每個 `{f > c}` 可測。 -/
def Measurable (M : SigmaAlgebra α) (f : α → Real) : Prop := ∀ c, M.meas (fun x => c < f x)

/-- 上水平集。 -/
def above (f : α → Real) (c : Real) : Set α := fun x => c < f x
```

- `Set α` 在本庫就是 `α → Prop`（見第 1 章／`Set` 那一章），所以 `fun x => c < f x` 就是集合 `{x | f x > c}`。
- `Measurable M f`：對每個實數 `c`，集合 `{f > c}` 都屬於 `M`。這是教科書上「可測函數」的一種等價定義，剛好是分層和需要的：要量 `μ{f > t}`，就得先保證 `{f > t}` 可測。
- `above f c` 只是同一個集合的名字，方便書寫。

### 2 的冪與刻度

```lean
/-- `2ⁿ`（實數）。 -/
noncomputable def p2 : Nat → Real
  | 0 => 1
  | n + 1 => (1 + 1) * p2 n

/-- 刻度 `2⁻ⁿ`。 -/
noncomputable def dy (n : Nat) : Real := inv (p2 n)
```

- `p2 n` 是實數 `2ⁿ`，用遞迴定義（`2⁰ = 1`，`2ⁿ⁺¹ = 2·2ⁿ`）。寫成 `1 + 1` 而不是 `2`，是因為本庫的 `Real` 只有 `0`、`1` 和加法，`1 + 1` 最直接。
- `dy n = 1 / 2ⁿ`。`inv` 是本庫實數的倒數函式。
- `noncomputable` 的意思是「這個定義不能真的執行計算」：本庫的實數是用公理化/構造方式定義的，無法產生可執行程式碼，所以要標註。

### 分層和

```lean
/-- **分層和**。 -/
noncomputable def L (m : FiniteMeasure M) (n : Nat) (f : α → Real) : Real :=
  partialSum (fun k => dy n * m.μ (above f (natCast (k + 1) * dy n))) (4 ^ n)
```

- `m : FiniteMeasure M`：有限測度（第 104 章），`m.μ s` 是集合 `s` 的大小，欄位包括非負 `nonneg`、空集為 0 `empty`、可數可加 `countable_add`。
- `partialSum u N` 是前 `N` 項和 `u 0 + ⋯ + u (N−1)`（第 18 章 `Series`）。
- 第 `k` 項 `dy n * m.μ (above f (natCast (k + 1) * dy n))` 就是 `2⁻ⁿ · μ{f > (k+1)·2⁻ⁿ}`。`natCast` 把自然數轉成實數。
- 一共加 `4 ^ n` 項（自然數的 4ⁿ）。

### Lebesgue 積分

```lean
/-- **Lebesgue 積分**（非負可測函數）：`∫ f dμ = I`。 -/
def HasLInt (f : α → Real) (I : Real) : Prop := SeqTendsTo (fun n => L m n f) I
```

`HasLInt m f I` 讀作「`f` 對 `m` 的積分是 `I`」，定義就是「分層和數列收斂到 `I`」。`SeqTendsTo` 是第 17 章 `Sequence` 的數列收斂：`∀ ε > 0, ∃ N, ∀ n ≥ N, |uₙ − L| < ε`。

注意這裡是用**命題**（「積分等於 `I`」）而不是函式（「積分的值」）來表達。好處是不用處理「積分不存在時該回傳什麼」的問題，這是本庫一貫的風格（例如 `HasSum`）。

## 招牌定理精講

### 定理：`L_mono_n`

- **Lean 敘述**：

```lean
/-- **`L n f ≤ L (n + 1) f`**。 -/
theorem L_mono_n (n : Nat) {f : α → Real} (hf : Measurable M f) : L m n f ≤ L m (n + 1) f := by
```

- **白話翻譯**：`m` 是有限測度（在 `variable (m : FiniteMeasure M)` 宣告，自動成為參數），`f` 是可測函數（假設 `hf`）。那麼第 `n` 階分層和不超過第 `n+1` 階分層和。一句話：**刻度切細，分層和只會變大**。

- **證明思路**：
  1. `L (n+1) f` 有 `4ⁿ⁺¹ = 4·4ⁿ` 項。把它拆成「前 `2·4ⁿ` 項」加「後 `2·4ⁿ` 項」。後半段每項都 ≥ 0，所以只要證前半段 ≥ `L n f`。
  2. 把前 `2·4ⁿ` 項兩兩配對：第 `2k` 項和第 `2k+1` 項配成一對，共 `4ⁿ` 對。
  3. 證明每一對 ≥ `L n f` 的第 `k` 項。新刻度是 `δ = 2⁻⁽ⁿ⁺¹⁾`，舊刻度是 `2δ`。舊的第 `k` 項是 `2δ · μ{f > (k+1)·2δ}`。新的一對是
     `δ · μ{f > (2k+1)δ} + δ · μ{f > (2k+2)δ}`。
     - 第二項的高度 `(2k+2)δ = (k+1)·2δ` 跟舊的一模一樣。
     - 第一項的高度 `(2k+1)δ` 比較低，集合 `{f > (2k+1)δ}` 比較大，測度也比較大。
     所以一對 ≥ `δ·A + δ·A = 2δ·A`（`A` 是舊的測度），正好等於舊的第 `k` 項。
  4. 逐項比較的不等式加起來，就得到結論。

  畫成圖：舊的一片厚 `2δ` 的長方形，被換成兩片厚 `δ` 的長方形，其中上半片高度不變、下半片高度只會更高。

- **Lean 證明逐段解說**：

```lean
  unfold L
  have hd := dy_succ n
  have hpos := dy_pos (n + 1)
  rw [show 4 ^ (n + 1) = (4 ^ n + 4 ^ n) + (4 ^ n + 4 ^ n) by rw [Nat.pow_succ]; omega,
    partialSum_add_len, partialSum_pairs]
```

  - `unfold L`：把 `L` 展開成 `partialSum …` 的形式。
  - `hd : dy n = dy (n + 1) + dy (n + 1)`（引理 `dy_succ`，即 `2⁻ⁿ = 2·2⁻⁽ⁿ⁺¹⁾`），`hpos : 0 < dy (n + 1)`。
  - `rw [show … by …]`：先就地證明自然數等式 `4ⁿ⁺¹ = (4ⁿ+4ⁿ)+(4ⁿ+4ⁿ)`（`Nat.pow_succ` 把 `4ⁿ⁺¹` 化成 `4ⁿ * 4`，再交給 `omega` 處理線性算術），再拿來改寫目標。
  - `partialSum_add_len`：`partialSum u (a + b) = partialSum u a + partialSum (fun k => u (a + k)) b`，把和拆成前 `a` 項與後 `b` 項（紙筆步驟 1）。
  - `partialSum_pairs`：`partialSum u (N + N) = partialSum (fun k => u (k + k) + u (k + k + 1)) N`，兩兩配對（紙筆步驟 2）。

```lean
  have rest : 0 ≤ partialSum (fun k => dy (n + 1) * m.μ (above f (natCast (4 ^ n + 4 ^ n + k + 1) * dy (n + 1))))
      (4 ^ n + 4 ^ n) :=
    partialSum_nonneg (fun k => mul_nonneg (le_of_lt hpos) (m.nonneg _ (hf _))) _
```

  後半段非負：每項是正數 `dy (n+1)` 乘上非負的測度（`m.nonneg` 需要集合可測，由 `hf _` 提供），用 `partialSum_nonneg` 加起來仍非負。

```lean
  have pair : ∀ k, dy n * m.μ (above f (natCast (k + 1) * dy n))
      ≤ dy (n + 1) * m.μ (above f (natCast (k + k + 1) * dy (n + 1)))
        + dy (n + 1) * m.μ (above f (natCast (k + k + 1 + 1) * dy (n + 1))) := fun k => by
    have e1 : natCast (k + k + 1 + 1) * dy (n + 1) = natCast (k + 1) * dy n := by
      rw [hd, show k + k + 1 + 1 = (k + 1) + (k + 1) by omega, natCast_add]; grind
    have e2 : natCast (k + k + 1) * dy (n + 1) ≤ natCast (k + 1) * dy n := by
      rw [← e1, show (natCast (k + k + 1 + 1) : Real) = natCast (k + k + 1) + 1 from rfl]
      generalize (natCast (k + k + 1) : Real) = c; grind
```

  這是紙筆步驟 3 的逐對比較。
  - `e1`：`(2k+2)·δ = (k+1)·2δ`，第二個新高度等於舊高度。先用 `hd` 把 `dy n` 換成 `dy(n+1) + dy(n+1)`，把 `k+k+1+1` 寫成 `(k+1)+(k+1)`，再用 `natCast_add` 把自然數加法搬到實數，剩下的環恆等式交給 `grind`。
  - `e2`：`(2k+1)·δ ≤ (k+1)·2δ`，第一個新高度比較低。`natCast (m+1)` 在本庫**定義上**就等於 `natCast m + 1`，所以可以用 `rfl` 證明。`generalize … = c` 把那個複雜的實數換成一個新變數 `c`，讓 `grind` 只需要處理 `c * δ ≤ (c + 1) * δ`（配合 `hpos`）。

```lean
    have hμ : m.μ (above f (natCast (k + 1) * dy n)) ≤ m.μ (above f (natCast (k + k + 1) * dy (n + 1))) :=
      m.mono (hf _) (hf _) (above_anti f e2)
    rw [e1]
    generalize m.μ (above f (natCast (k + 1) * dy n)) = A at hμ ⊢
    generalize m.μ (above f (natCast (k + k + 1) * dy (n + 1))) = B at hμ ⊢
    have h1 : dy n * A = dy (n + 1) * A + dy (n + 1) * A := by rw [hd]; grind
    have := mul_le_mul_right hμ (le_of_lt hpos)
    grind
```

  - `above_anti f e2`：高度越低，上水平集越大（`c ≤ d ⇒ {f > d} ⊆ {f > c}`）。
  - `m.mono`：測度的單調性（第 104 章），小集合的測度 ≤ 大集合的測度。於是得到 `hμ : A ≤ B`。
  - `rw [e1]` 把第二個新項的高度換成舊高度，兩者變成同一個 `A`。
  - 兩次 `generalize` 把冗長的測度值命名成 `A`、`B`，目標變成 `dy n * A ≤ δ * B + δ * A`。
  - `h1`：`2δ·A = δ·A + δ·A`；`mul_le_mul_right`：`A ≤ B ⇒ A·δ ≤ B·δ`。最後 `grind` 把這些線性關係組合起來。

```lean
  have := partialSum_le pair (4 ^ n)
  grind
```

  最後一步：`partialSum_le` 把逐項不等式加總成「舊和 ≤ 配對後的和」，再加上 `rest`（後半段 ≥ 0），`grind` 完成 `L n f ≤ 前半段 + 後半段`。

### 定理：`hasLInt_of_bdd`

- **Lean 敘述**：

```lean
/-- 有上界 ⇒ 積分存在。 -/
theorem hasLInt_of_bdd {f : α → Real} (hf : Measurable M f) {B : Real} (hB : ∀ n, L m n f ≤ B) :
    ∃ I, HasLInt m f I ∧ I ≤ B := by
```

- **白話翻譯**：`f` 可測（`hf`），而且所有分層和都不超過某個常數 `B`（`hB`）。那麼存在一個實數 `I`，使得 `f` 的 Lebesgue 積分是 `I`，而且 `I ≤ B`。一句話：**分層和有界，積分就存在，而且不超過那個界**。

- **證明思路**：`L n f` 是遞增（`L_mono_n`）且有上界（`hB`）的實數列。實數的**單調收斂定理**（遞增有上界的數列必收斂，這是實數完備性的推論）給出極限 `I`。又因為每一項都 ≤ `B`，極限也 ≤ `B`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨I, hI⟩ := monotone_convergence (fun n => L_mono_n m n hf) ⟨B, hB⟩
  exact ⟨I, hI.1, lim_le_of_le hB hI.1⟩
```

  - `monotone_convergence`（第 17 章 `Sequence`）的敘述是：`(∀ n, u n ≤ u (n + 1)) → (∃ B, ∀ n, u n ≤ B) → ∃ L, SeqTendsTo u L ∧ ∀ n, u n ≤ L`。這裡第一個參數用 `fun n => L_mono_n m n hf` 提供遞增性，第二個參數用匿名建構子 `⟨B, hB⟩` 提供「存在上界」。
  - `obtain ⟨I, hI⟩ := …` 把存在量詞拆開：拿到極限 `I` 和性質 `hI`（`hI.1` 是收斂、`hI.2` 是每項 ≤ `I`）。
  - `lim_le_of_le`（第 18 章 `Series`）：數列每項 ≤ `B` 且收斂到 `I`，則 `I ≤ B`。
  - 最後 `exact ⟨I, hI.1, lim_le_of_le hB hI.1⟩` 組出「存在 `I`，滿足 `HasLInt` 且 `I ≤ B`」。因為 `HasLInt` 的定義本來就是 `SeqTendsTo (fun n => L m n f) I`，`hI.1` 可以直接用。

### 定理：`dy_tendsTo`

- **Lean 敘述**：

```lean
theorem dy_tendsTo : SeqTendsTo dy 0 := fun ε hε => by
```

- **白話翻譯**：刻度數列 `2⁻ⁿ` 收斂到 0。後面的章節（例如證明 `L n f` 真的逼近積分時）會用到「刻度可以任意小」。

- **證明思路**：給定 `ε > 0`。由阿基米德性質，有自然數 `N > 1/ε`。對 `n ≥ N`，有 `2ⁿ ≥ n + 1 > n ≥ N > 1/ε`，所以 `2⁻ⁿ < ε`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [show dy n - 0 = dy n by grind, abs_of_nonneg (le_of_lt (dy_pos n))]
```

  `archimedean x : ∃ n : Nat, x < natCast n`，取 `N` 使 `1/ε < N`。`refine ⟨N, fun n hn => ?_⟩` 先填好 `N`，把剩下的部分留成目標 `?_`。再把 `|dy n − 0|` 化簡成 `dy n`（`dy n > 0` 所以絕對值可以拿掉）。

```lean
  have hge : (natCast n : Real) + 1 ≤ p2 n := by
    rw [← natCast_pow2]
    have : n + 1 ≤ 2 ^ n := succ_le_pow2 n
    -- …（省略：把自然數不等式搬到實數）
    grind
  have hNn : (natCast N : Real) ≤ natCast n := by
    -- …（省略）
```

  `hge`：實數版的 `n + 1 ≤ 2ⁿ`。先用 `natCast_pow2` 把 `p2 n` 寫成 `natCast (2 ^ n)`，再用自然數的 `succ_le_pow2` 搭配 `natCast_add`、`natCast_nonneg` 把不等式搬到實數。`hNn` 同理，把 `N ≤ n` 搬成實數不等式。這種「自然數不等式 → 實數不等式」的搬運，本庫是用「`b = a + (b − a)`，而 `natCast (b − a) ≥ 0`」的手法完成。

```lean
  have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hp := dy_p2 n
  have m1 := mul_lt_mul_left (show inv ε < p2 n by grind) hε
  rw [ie] at m1
  rcases le_total ε (dy n) with h | h
  · exfalso; have := mul_le_mul_right h (le_of_lt (p2_pos n)); grind
  · rcases em (dy n = ε) with e | e
    · exfalso; rw [e] at hp; grind
    · exact ⟨h, e⟩
```

  - `m1`：由 `1/ε < 2ⁿ` 兩邊乘 `ε` 得 `1 < ε·2ⁿ`。
  - `hp : dy n * p2 n = 1`。
  - 用 `le_total` 分情況：若 `ε ≤ dy n`，兩邊乘 `2ⁿ` 得 `ε·2ⁿ ≤ 1`，與 `m1` 矛盾（`exfalso` 把目標換成 `False`）。否則 `dy n ≤ ε`，再用排中律 `em` 排除 `dy n = ε`（會推出 `ε·2ⁿ = 1`，同樣矛盾）。
  - 最後 `⟨h, e⟩`：本庫的 `<` 定義為 `a ≤ b ∧ a ≠ b`（`Order.lean`），所以「嚴格小於」就是把「≤」和「≠」兩個證明配成一對。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `p2_pos` | `2ⁿ > 0` | 對 `n` 結構遞迴，`mul_pos` |
| `dy_pos` | `2⁻ⁿ > 0` | 正數的倒數為正 `inv_pos` |
| `dy_succ` | `2⁻ⁿ = 2⁻⁽ⁿ⁺¹⁾ + 2⁻⁽ⁿ⁺¹⁾` | 用 `mul_inv_cancel` 與 `calc` 推出 `inv p = 2·inv(2p)` |
| `dy_p2` | `2⁻ⁿ · 2ⁿ = 1` | `mul_inv_cancel` |
| `above_anti` | `c ≤ d ⇒ {f > d} ⊆ {f > c}` | `lt_of_le_of_lt` |
| `above_meas` | 可測函數的上水平集可測 | 直接套定義 |
| `partialSum_nonneg`、`partialSum_le` | 每項非負 ⇒ 部分和非負；逐項 ≤ ⇒ 部分和 ≤ | 對項數結構遞迴 + `grind` |
| `partialSum_add_len` | 前 `a+b` 項和 = 前 `a` 項 + 接下來 `b` 項 | 對 `b` 歸納 |
| `partialSum_pairs` | 前 `2N` 項和 = 兩兩配對後的 `N` 項和 | 對 `N` 歸納 |
| `sumC` | 前 `n` 項逐項相等 ⇒ 部分和相等 | `induction` |
| `L_nonneg` | 分層和 ≥ 0 | `partialSum_nonneg` + 測度非負 |
| `L_mono_f` | `f ≤ g` ⇒ `L n f ≤ L n g` | 上水平集包含 ⇒ 測度單調 ⇒ `partialSum_le` |
| `L_mono_le` | `i ≤ j` ⇒ `L i f ≤ L j f` | 寫 `j = i + k`，對 `k` 歸納反覆用 `L_mono_n` |
| `L_le_int` | 每個分層和 ≤ 積分 `I` | 遞增數列每項 ≤ 極限 `le_lim_of_mono` |
| `natCast_pow2` | `natCast (2ⁿ) = p2 n` | 對 `n` 遞迴 |
| `pow2_le_pow4`、`one_le_pow2`、`succ_le_pow2` | `2ⁿ ≤ 4ⁿ`、`1 ≤ 2ⁿ`、`n+1 ≤ 2ⁿ`（自然數） | 結構遞迴 + `omega` |
| `partialSum_const`、`partialSum_zero'` | 常數列前 `n` 項和 = `n·c`；零列和為 0 | 結構遞迴 |

## 本章值得注意的 Lean 寫法

- **`variable (m : FiniteMeasure M)`**：在檔案中段宣告後，之後每個用到 `m` 的定理都會自動多一個顯式參數 `m`。所以呼叫時寫 `L_mono_n m n hf`，`m` 要放在最前面。
- **以模式匹配定義的定理**：例如
  ```lean
  theorem p2_pos : ∀ n, 0 < p2 n
    | 0 => zero_lt_one
    | n + 1 => mul_pos (by grind) (p2_pos n)
  ```
  這是用「結構遞迴」直接寫出證明：`n = 0` 一種情況、`n + 1` 一種情況，後者可以呼叫 `p2_pos n`（等同歸納假設）。Lean 會自動檢查遞迴會終止。
- **`show … ; …`**：`show` 把目標換成一個「定義上相等」的寫法，例如 `partialSum u (n+1)` 展開後就是 `partialSum u n + u n`，用 `show` 寫明出來，之後的 `grind` 才看得懂。
- **`rw [show A = B by tac]`**：當場證明一個等式並立刻用它改寫，避免另外寫 `have`。
- **`generalize e = x at h ⊢`**：把式子 `e` 在假設 `h` 和目標（`⊢`）中都換成新變數 `x`。好處是讓 `grind` 不必看穿複雜的測度表達式，只當它是一個普通實數。
- **`obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij`**（在 `L_mono_le`）：`i ≤ j` 推出 `∃ k, j = i + k`；模式中的 `rfl` 會直接把 `j` 全部代換成 `i + k`。
- **`attribute [local instance] Classical.propDecidable`**：讓本檔之後可以對任何命題做「是或否」的判斷（古典邏輯），`em`（排中律）在 `dy_tendsTo` 裡就用到。
- **`<` 是一對證明**：本庫的 `a < b` 定義為 `a ≤ b ∧ a ≠ b`，所以常看到 `(p2_pos n).2`（取出「≠」部分）與 `⟨h, e⟩`（組出 `<`）。
- **`rcases h with h | h`**：把「或」拆成兩個分支分別證明。

## 小結

本章用「沿 y 軸切片」的離散分層和 `L m n f` 定義非負可測函數的 Lebesgue 積分：證明分層和隨刻度變細而遞增（`L_mono_n`）、隨函數變大而變大（`L_mono_f`），有上界時就收斂（`hasLInt_of_bdd`），極限即為積分。後續的第 107 章（`MCT`，單調收斂定理）與第 108 章（`LayerCount`，分層計數）直接 `import` 本章，第 109 章以後的積分線性、控制收斂定理也都以這裡的 `L` 與 `HasLInt` 為基礎。
