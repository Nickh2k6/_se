# 第 17 章　Sequence：數列極限、單調收斂與 Cauchy 判準

> 原始檔：`Minilib/Sequence.lean`（約 328 行）　依賴：`Real`（第 12 章）、`Limits`（第 13 章）　新增公理：無

## 本章重點

這一章建立「**數列極限**」`SeqTendsTo`，並證明實分析裡三個最常被引用的數列定理：

1. **單調收斂定理**（`monotone_convergence`）：遞增而且有上界的實數列一定收斂，極限就是它的上確界。
2. **Cauchy 判準**（`cauchy_iff`）：實數列收斂 ⇔ 它是 Cauchy 數列；途中順便證出 **Bolzano–Weierstrass 定理**（有界數列有聚點）。
3. **連續的數列刻劃**（`continuousAt_iff_seq`）：`f` 在 `a` 連續 ⇔ 每個收斂到 `a` 的數列 `uₙ` 都讓 `f(uₙ)` 收斂到 `f(a)`。

本檔**沒有新增任何公理**；用到實數「完備性」的地方都是呼叫第 12 章的公理 `completeness`。第 13 章的 `TendsTo` 是「函數極限」（ε-δ），本章的 `SeqTendsTo` 是「數列極限」（ε-N），本庫沒有更抽象的統一框架（Mathlib 用的 Filter），兩套定義就靠本章的數列刻劃接起來。後面的級數（第 18 章）、積分、指數函數、拓樸等幾十個模組都建立在本章之上。

## 數學背景

### 數列極限（ε-N 定義）

數列（sequence）就是一個「自然數 → 數」的函式 `u : ℕ → F`，`u n` 寫成 `uₙ`。說「`uₙ` 收斂到 `L`」意思是：

> 不管你要求多小的誤差 `ε > 0`，總能找到一個起點 `N`，從第 `N` 項以後，每一項與 `L` 的距離都小於 `ε`。

例如 `uₙ = 1/(n+1)`：要求誤差 `ε = 0.01`，就取 `N = 100`，之後每一項都 `≤ 1/101 < 0.01`。

和函數極限（第 13 章的 ε-δ）比較：函數極限是「`x` 夠靠近 `a`（距離 `< δ`）」，數列極限是「`n` 夠大（`≥ N`）」。

### 完備性與單調收斂

**上確界**（supremum，最小上界）：集合 `S` 的上確界 `L` 是「所有上界裡最小的那個」。第 12 章的公理 `completeness` 說：實數裡任何非空、有上界的集合都有上確界。這是實數和有理數最大的差別（有理數 `{x | x² < 2}` 沒有有理數的上確界）。

**單調收斂定理**的直覺：遞增數列 `u₀ ≤ u₁ ≤ u₂ ≤ …` 一路往上爬，又被天花板 `B` 擋住，它只能越來越擠向某個高度——那個高度就是集合 `{uₙ}` 的上確界 `L`。證明：給 `ε`，因為 `L − ε` 不是上界，所以某一項 `u_N > L − ε`；遞增讓之後的項都 `> L − ε`；又全部 `≤ L`。所以從 `N` 之後都落在 `(L − ε, L]` 裡。

### Cauchy 數列

**Cauchy 數列**：「項與項之間越來越靠近」——對每個 `ε > 0`，從某項之後任兩項的距離都 `< ε`。它的好處是**不需要事先知道極限是多少**。

- 收斂 ⇒ Cauchy：兩項都靠近 `L`（各差 `< ε/2`），它們彼此就差 `< ε`（三角不等式）。這在任何有序域都對。
- Cauchy ⇒ 收斂：這一步**需要完備性**（有理數的 `1, 1.4, 1.41, 1.414, …` 是 Cauchy 卻沒有有理數極限）。

本庫的證明路線（不需要「子數列」這個概念）：

1. Cauchy ⇒ 有界（`cauchy_bounded`）。
2. 有界數列有「上極限」`L`（`limsup_exists`）：取 `S = {x | 有無限多項 ≥ x}` 的上確界。這個 `L` 滿足 (a) 無限多項 `> L − ε`；(b) 從某項起都 `< L + ε`。
3. 有了 (a)(b)，再用 Cauchy 性質把「無限多項靠近 `L`」升級成「從某項起所有項都靠近 `L`」。

**Bolzano–Weierstrass 定理**（有界數列必有收斂子數列）在這裡以「聚點形式」出現：有某個 `L`，對每個 `ε` 和每個 `N`，`N` 之後都還找得到一項離 `L` 小於 `ε`。

### 連續的數列刻劃

「`f` 在 `a` 連續」（第 13 章 `ContinuousAt`）是 ε-δ 定義。本章證明它等價於：「凡是 `uₙ → a` 的數列，都有 `f(uₙ) → f(a)`」。

- ⇒ 方向直接：`uₙ` 進到 `a` 的 `δ` 範圍內，`f(uₙ)` 就進到 `f(a)` 的 `ε` 範圍內。
- ⇐ 方向用反證：如果不連續，就有一個 `ε` 讓每個 `δ = 1/(n+1)` 都找得到「壞點」`xₙ`（離 `a` 小於 `1/(n+1)`，但 `|f(xₙ) − f(a)| ≥ ε`）。這些壞點組成的數列收斂到 `a`，但 `f(xₙ)` 卻不收斂到 `f(a)`，矛盾。「對每個 `n` 都挑一個點」要用到**選擇**（`Classical.choose`）。

## 定義與符號

本章前半段（`namespace LinearOrderedField`）對**任意線性有序域** `F` 成立（第 4 章 `Order` 的 `LinearOrderedField`：有加減乘除和全序的數系，例如有理數、實數）；後半段（`namespace RealAnalysis`）只對實數 `Real`，因為要用完備性。

### `SeqTendsTo`：數列極限

```lean
/-- 數列 `u` 收斂到 `L`：`∀ ε > 0, ∃ N, ∀ n ≥ N, |uₙ − L| < ε`。 -/
def SeqTendsTo (u : Nat → F) (L : F) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → abs (u n - L) < ε
```

- `u : Nat → F`：數列，第 `n` 項是 `u n`。
- `L : F`：候選極限。
- 結果型別是 `Prop`（命題），所以 `SeqTendsTo u L` 是一句「可以被證明的話」，而不是可以計算的東西。
- 內容逐字翻譯：對所有 `ε`，若 `0 < ε`，就存在自然數 `N`，使得所有 `n ≥ N` 都有 `|uₙ − L| < ε`。

因為它是「`∀ ε, 0 < ε → …`」的形狀，證明裡常見 `hu ε hε` 這種寫法：把假設 `hu : SeqTendsTo u L` 當函式，餵它 `ε` 和 `0 < ε` 的證明，就得到「存在 `N`」。

### `IsCauchy`：Cauchy 數列

```lean
/-- **Cauchy 數列**：`∀ ε > 0, ∃ N, ∀ m, n ≥ N, |uₘ − uₙ| < ε`。 -/
def IsCauchy (u : Nat → F) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → abs (u m - u n) < ε
```

和 `SeqTendsTo` 很像，只是把「`uₙ` 與 `L` 比」換成「`uₘ` 與 `uₙ` 互比」，所以完全不提極限。

### `runMax`：前 `n+1` 項絕對值的最大值

```lean
/-- 前 `n + 1` 項絕對值的最大值。 -/
noncomputable def runMax (u : Nat → F) : Nat → F
  | 0 => abs (u 0)
  | n + 1 => max (runMax u n) (abs (u (n + 1)))
```

用遞迴定義：`runMax u 0 = |u₀|`，`runMax u (n+1) = max(runMax u n, |u_{n+1}|)`。它只是證明「Cauchy ⇒ 有界」時拿來處理「前面有限多項」的工具。`noncomputable` 的意思是：Lean 不會替它產生可執行的程式碼（因為 `max` 在一般有序域上要用古典邏輯判斷大小，無法真的計算），但在證明裡照常可以用。

### 一個小提醒：本庫的 `<`

第 4 章定義 `a < b` 為 `a ≤ b ∧ a ≠ b`（「小於等於而且不相等」）。所以本章常看到：

- `⟨h, hne⟩` 直接組出一個 `<` 的證明（`h : L ≤ M`、`hne : L ≠ M`）；
- `hK.right` 從 `0 < x` 取出 `0 ≠ x`。

## 招牌定理精講

### 定理：`RealAnalysis.monotone_convergence`

- **Lean 敘述**：

```lean
theorem monotone_convergence {u : Nat → Real} (hmono : ∀ n, u n ≤ u (n + 1))
    (hbd : ∃ B, ∀ n, u n ≤ B) : ∃ L, SeqTendsTo u L ∧ ∀ n, u n ≤ L := by
```

- **白話翻譯**：
  - `u : Nat → Real`：一個實數列。
  - `hmono`：每一項都不大於下一項（遞增）。
  - `hbd`：存在 `B`，所有項都 `≤ B`（有上界）。
  - 結論：存在 `L`，使得 `uₙ → L`，而且 `L` 是一個上界（每一項都 `≤ L`）。

  一句話：**遞增且有上界的實數列收斂，極限不小於任何一項。**

- **證明思路**：
  1. 令 `S = {uₙ | n ∈ ℕ}`（數列的值域）。`S` 非空（有 `u₀`）、有上界（`B`）。
  2. 由完備性，`S` 有上確界 `L`。因為 `L` 是上界，所以每項 `uₙ ≤ L`。
  3. 給 `ε > 0`。`L − ε/2` 不是上界，所以有某項 `u_N > L − ε/2`。
  4. 對 `n ≥ N`，遞增給出 `uₙ ≥ u_N > L − ε/2`，又 `uₙ ≤ L`，所以 `|uₙ − L| < ε/2 < ε`。

- **Lean 證明逐段解說**：

```lean
  let S : Set Real := fun v => ∃ n, v = u n
  have hSne : ∃ v, v ∈ S := ⟨u 0, 0, rfl⟩
  obtain ⟨B, hB⟩ := hbd
  have hSbd : ∃ b, ∀ v ∈ S, v ≤ b := ⟨B, fun v ⟨n, hv⟩ => by rw [hv]; exact hB n⟩
```

第 1 步。本庫的集合是「謂詞式」的（第 11 章：`Set α := α → Prop`），所以 `S` 就是「`v` 等於某個 `u n`」這個條件。`hSne` 用 `u 0` 當見證（`⟨u 0, 0, rfl⟩`：值是 `u 0`、指標 `n = 0`、`u 0 = u 0` 由 `rfl` 成立）。`hSbd` 說 `B` 是 `S` 的上界：拿到 `v ∈ S` 就拆出 `n` 和 `v = u n`，改寫後用 `hB n`。

```lean
  obtain ⟨L, hL⟩ := completeness S hSne hSbd
  have hub : ∀ n, u n ≤ L := fun n => hL.left (u n) ⟨n, rfl⟩
  refine ⟨L, fun ε hε => ?_, hub⟩
```

第 2 步。呼叫完備性公理，得到 `L` 和 `hL`（`hL.left`：`L` 是上界；`hL.right`：`L` 不大於任何上界）。`hub` 就是結論的第二部分。`refine ⟨L, fun ε hε => ?_, hub⟩` 把結論拆開：極限選 `L`、上界部分交給 `hub`，剩下 `?_`（「給定 `ε`，找 `N`」）留作新目標。

```lean
  obtain ⟨x, ⟨N, hxN⟩, hx⟩ := exists_lt_of_sup (half_pos hε) hSne hSbd hL
  refine ⟨N, fun n hn => ?_⟩
  rw [hxN] at hx
```

第 3 步。`exists_lt_of_sup`（第 12 章）說：上確界減掉任何正數就不是上界，所以有 `x ∈ S` 使 `L − ε/2 < x`。這裡 `half ε` 就是 `ε/2`（第 4 章定義 `half ε = ε * inv (1 + 1)`）。`x ∈ S` 又拆成 `N` 和 `x = u N`。把 `hx` 改寫成 `L − ε/2 < u N`。

```lean
  exact abs_sub_lt_of_mem (lt_of_lt_of_le hx (mono_le hmono hn))
    (le_trans _ _ _ (hub n) (le_of_lt (lt_add_of_pos (half_pos hε)))) (half_lt_self hε)
```

第 4 步。`abs_sub_lt_of_mem`（第 4 章）：若 `s − h < y ≤ s + h` 且 `h < δ`，則 `|y − s| < δ`。這裡 `y = uₙ`、`s = L`、`h = ε/2`、`δ = ε`：

- 下界：`L − ε/2 < u_N ≤ uₙ`，其中 `u_N ≤ uₙ` 來自 `mono_le`（「逐項遞增 ⇒ 整體遞增」，本章前面用歸納法證的）。
- 上界：`uₙ ≤ L ≤ L + ε/2`。
- `ε/2 < ε`：`half_lt_self`。

### 定理：`RealAnalysis.tendsTo_of_cauchy`（以及 `limsup_exists`）

- **Lean 敘述**：

```lean
theorem tendsTo_of_cauchy {u : Nat → Real} (hu : IsCauchy u) : ∃ L, SeqTendsTo u L := by
```

- **白話翻譯**：`u` 是實數列，`hu` 說它是 Cauchy 數列；結論是存在 `L` 使 `uₙ → L`。一句話：**實數中每個 Cauchy 數列都收斂**（這正是「實數是完備的」的另一種說法）。配上反方向 `cauchy_of_tendsTo`，就得到

```lean
theorem cauchy_iff {u : Nat → Real} : IsCauchy u ↔ ∃ L, SeqTendsTo u L :=
  ⟨tendsTo_of_cauchy, fun ⟨_, hL⟩ => cauchy_of_tendsTo hL⟩
```

- **證明思路**：
  1. Cauchy ⇒ 有界：`|uₙ| ≤ B`（`cauchy_bounded`）。
  2. 有界 ⇒ 有「上極限」`L`，滿足 (a) 對任意 `N` 都有 `m ≥ N` 使 `u_m > L − ε/2`；(b) 某個 `N'` 之後全部 `< L + ε/2`（`limsup_exists`）。
  3. 取 Cauchy 的 `N`（任兩項差 `< ε/2`）。對 `n ≥ N`：
     - 由 (a) 找 `m ≥ N` 使 `u_m > L − ε/2`，又 `|uₙ − u_m| < ε/2`，所以 `uₙ > L − ε`。
     - 由 (b)，`u_{N+N'} < L + ε/2`，又 `|uₙ − u_{N+N'}| < ε/2`，所以 `uₙ < L + ε`。
  4. 合起來 `|uₙ − L| < ε`。

  核心工具 `limsup_exists` 的敘述是：

```lean
theorem limsup_exists {u : Nat → Real} {B : Real} (hB : ∀ n, abs (u n) ≤ B) :
    ∃ L, (∀ ε, 0 < ε → ∀ N, ∃ n, N ≤ n ∧ L - ε < u n) ∧
      (∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → u n < L + ε) := by
```

  它的證明：令 `S = {x | 對每個 N，都有 n ≥ N 使 x ≤ uₙ}`（「無限多項 `≥ x`」的那些 `x`）。`−B ∈ S`（所有項都 `≥ −B`），`B` 是 `S` 的上界，所以 `S` 有上確界 `L`。
  - (a)：`L − ε` 不是上界，所以有 `x ∈ S` 且 `x > L − ε`；`x ∈ S` 給出 `N` 之後有項 `≥ x > L − ε`。
  - (b)：反證。若 (b) 不成立，則對每個 `N` 都有 `n ≥ N` 使 `uₙ ≥ L + ε`，也就是 `L + ε ∈ S`；但 `L` 是 `S` 的上界，`L + ε ≤ L` 矛盾。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨B, hB⟩ := cauchy_bounded hu
  obtain ⟨L, ha, hb⟩ := limsup_exists hB
  refine ⟨L, fun ε hε => ?_⟩
```

步驟 1、2：拿到界 `B`，再拿到上極限 `L` 與性質 `ha`（即 (a)）、`hb`（即 (b)）。目標變成「給 `ε`，找 `N`」。

```lean
  have hh := half_pos hε
  obtain ⟨N, hN⟩ := hu (half ε) hh
  obtain ⟨N', hN'⟩ := hb (half ε) hh
  refine ⟨N, fun n hn => ?_⟩
```

步驟 3 的準備：用 `ε/2` 分別餵 Cauchy 假設（得 `N`）與性質 (b)（得 `N'`）。宣告起點就是 `N`。

```lean
  obtain ⟨m, hm, hlo⟩ := ha (half ε) hh N
  have := hN n m hn hm
  have := hN' (N + N') (Nat.le_add_left N' N)
  have := hN n (N + N') hn (Nat.le_add_right N N')
  have := half_add ε
  show abs (u n - L) < ε
  grind [abs]
```

把四個不等式放進脈絡：`L − ε/2 < u_m`、`|uₙ − u_m| < ε/2`、`u_{N+N'} < L + ε/2`、`|uₙ − u_{N+N'}| < ε/2`，再加上 `ε/2 + ε/2 = ε`（`half_add`）。最後交給 `grind [abs]`：`grind` 是 Lean 的自動推理 tactic（本庫透過第 5 章 `Grind` 橋接到有序域），`[abs]` 讓它把絕對值的定義展開（`|x| = if 0 ≤ x then x else −x`）分情況處理，自動完成線性不等式推理。注意這裡沒有寫任何「三角不等式」，全由 `grind` 處理。

`Nat.le_add_left N' N : N' ≤ N + N'`、`Nat.le_add_right N N' : N ≤ N + N'` 是 Lean core 的自然數引理。

順帶一提，`bolzano_weierstrass` 也是 `limsup_exists` 的直接推論：(a) 給出「`N + N'` 之後有項 `> L − ε`」，(b) 給出「`N'` 之後都 `< L + ε`」，兩者夾住就是 `|uₙ − L| < ε`。

### 定理：`RealAnalysis.continuousAt_of_seq`

- **Lean 敘述**：

```lean
theorem continuousAt_of_seq {f : Real → Real} {a : Real}
    (h : ∀ u : Nat → Real, SeqTendsTo u a → SeqTendsTo (fun n => f (u n)) (f a)) :
    ContinuousAt f a := by
```

- **白話翻譯**：
  - `f : Real → Real`、`a : Real`：實函數與一個點。
  - `h`：對每個數列 `u`，只要 `uₙ → a`，就有 `f(uₙ) → f(a)`。
  - 結論：`f` 在 `a` 連續（ε-δ 意義，第 13 章）。

  一句話：**「保持數列收斂」可以推出「連續」**。和 `continuousAt_seq`（反方向）合起來就是 `continuousAt_iff_seq`。

- **證明思路**：反證法。
  1. 假設 `f` 在 `a` 不連續：有某個 `ε > 0`，對每個 `δ > 0` 都有 `x` 使 `|x − a| < δ` 但 `|f(x) − f(a)| ≥ ε`。
  2. 對每個 `n`，用 `δ = 1/(n+1)` 挑出這樣的 `xₙ`。
  3. 因為 `1/(n+1) → 0`，`xₙ → a`。
  4. 由假設 `h`，`f(xₙ) → f(a)`；但每一項都有 `|f(xₙ) − f(a)| ≥ ε`，矛盾。

- **Lean 證明逐段解說**：

```lean
  intro ε hε
  refine by_contra fun hno => ?_
  -- 不連續：每個 δ > 0 都有反例點
  have hbad : ∀ δ, 0 < δ → ∃ x, abs (x - a) < δ ∧ ε ≤ abs (f x - f a) := by
    intro δ hδ
    refine by_contra fun hx => hno ⟨δ, hδ, fun x _ hxd => ?_⟩
    refine by_contra fun hlt => hx ⟨x, hxd, le_of_not_lt hlt⟩
```

`ContinuousAt f a` 展開是 `∀ ε, 0 < ε → ∃ δ, …`，所以先 `intro ε hε`。接著 `by_contra`（反證法：假設目標不成立 `hno`，推出 `False`）。`hbad` 把「找不到 δ」翻成「每個 δ 都有壞點」，它本身也用兩層反證完成：若某個 δ 沒有壞點（`hx`），那這個 δ 就滿足連續的要求，與 `hno` 矛盾。`le_of_not_lt` 把「不是 `<`」轉成「`≥`」。

```lean
  have hpos : ∀ n : Nat, (0 : Real) < Field.inv (natCast n + 1) := fun n =>
    inv_pos (lt_of_le_of_lt (natCast_nonneg n) (lt_add_one _))
  let u : Nat → Real := fun n => Classical.choose (hbad _ (hpos n))
  have hu : ∀ n, abs (u n - a) < Field.inv (natCast n + 1) ∧ ε ≤ abs (f (u n) - f a) :=
    fun n => Classical.choose_spec (hbad _ (hpos n))
```

第 2 步「挑點」。`hpos`：`1/(n+1) > 0`（`natCast n` 是自然數 `n` 嵌入實數，第 12 章）。`Classical.choose` 從「存在 `x` 使 P(x)」的證明裡**取出**一個具體的 `x`（這需要選擇公理，Lean 內建）；`Classical.choose_spec` 則保證取出來的 `x` 真的滿足 P。於是 `u n` 是第 `n` 個壞點，`hu n` 記錄它的兩個性質。

```lean
  have hconv : SeqTendsTo u a := by
    intro η hη
    obtain ⟨N, hN⟩ := seq_inv_nat η hη
    refine ⟨N, fun n hn => lt_trans (hu n).left ?_⟩
    have h1 := hN n hn
    rwa [sub_zero, abs_of_nonneg (le_of_lt (hpos n))] at h1
```

第 3 步。用 `seq_inv_nat`（`1/(n+1) → 0`，本章由 Archimedean 性質證出）。`|uₙ − a| < 1/(n+1) < η`。`h1` 原本是 `|1/(n+1) − 0| < η`，用 `rwa` 改寫掉 `− 0` 和絕對值（正數的絕對值是自己）後直接當答案。

```lean
  obtain ⟨N, hN⟩ := h u hconv ε hε
  exact lt_irrefl _ (lt_of_lt_of_le (hN N (Nat.le_refl N)) (hu N).right)
```

第 4 步。把 `hconv` 餵給假設 `h`，得到 `f(uₙ) → f(a)`；取誤差 `ε` 得到 `N`。在第 `N` 項：`|f(u_N) − f(a)| < ε ≤ |f(u_N) − f(a)|`，推出 `x < x`，用 `lt_irrefl`（`x < x` 不可能）得到矛盾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `seq_const` | 常數列 `c, c, c, …` 收斂到 `c` | `N = 0`，`|c − c| = 0 < ε` |
| `seq_add` | `uₙ → L`、`vₙ → M` ⇒ `uₙ + vₙ → L + M` | 各取 `ε/2` 的起點，用 `N1 + N2` 當共同起點，`grind [abs]` |
| `seq_neg` | `uₙ → L` ⇒ `−uₙ → −L` | 同一個 `N`，`|−uₙ − (−L)| = |uₙ − L|` 由 `grind [abs]` |
| `seq_lt_false` | `L < M` 時不可能同時收斂到 `L` 和 `M` | 取 `ε = (M − L)/2`，同一項不能同時靠近兩者 |
| `seq_unique` | 數列極限唯一 | 反證 + `le_total` 分兩種大小關係套 `seq_lt_false` |
| `seq_const_mul` | `uₙ → L` ⇒ `c·uₙ → c·L` | 取誤差 `ε/(|c|+1)`，用 `|c(uₙ − L)| = |c||uₙ − L|` |
| `seq_shift` | `uₙ → L` ⇒ `u_{n+1} → L` | 同一個 `N`（`n+1 ≥ N`） |
| `seq_squeeze` | 夾擠定理：`uₙ ≤ vₙ ≤ wₙ`、外側都 → `L` ⇒ `vₙ → L` | 從兩側各拿一個不等式，`abs_sub_lt_of_lt` 合併 |
| `mono_le` | 逐項遞增 ⇒ `m ≤ n` 時 `u_m ≤ uₙ` | 寫 `n = m + k`，對 `k` 歸納 |
| `tendsTo_seq` | 函數極限 `f(x) → L`（`x → a`）、`uₙ → a` 且 `uₙ ≠ a` ⇒ `f(uₙ) → L` | 先拿 `δ`，再拿讓 `|uₙ − a| < δ` 的 `N` |
| `continuousAt_seq` | 連續 ⇒ 保持數列收斂（不需 `uₙ ≠ a`） | 同上，`uₙ = a` 的項用 `by_cases` 另外處理 |
| `cauchy_of_tendsTo` | 收斂 ⇒ Cauchy（任意有序域） | 兩項都與 `L` 差 `< ε/2`，`grind [abs]` |
| `le_runMax` | `k ≤ n` ⇒ `|u_k| ≤ runMax u n` | 對 `n` 歸納，分 `k < n+1` 與 `k = n+1` |
| `cauchy_bounded` | Cauchy ⇒ 有界 | 取 `ε = 1` 的 `N`，界為 `max(runMax u N, |u_N| + 1)` |
| `seq_inv_nat` | `1/(n+1) → 0` | Archimedean 性質找 `N > 1/ε`，再取倒數比大小 |
| `antitone_convergence` | 遞減且有下界的實數列收斂 | 對 `−uₙ` 用 `monotone_convergence`，再用 `seq_neg` 翻回來 |
| `continuousAt_iff_seq` | 連續 ⇔ 保持數列收斂 | 把 `continuousAt_seq` 與 `continuousAt_of_seq` 組成 `↔` |
| `limsup_exists` | 有界數列有上極限 `L`（見精講） | 對「無限多項 `≥ x`」的集合取上確界 |
| `bolzano_weierstrass` | 有界數列有聚點 | `limsup_exists` 的 (a)(b) 夾出 `|uₙ − L| < ε` |
| `cauchy_iff` | 實數列：Cauchy ⇔ 收斂 | `tendsTo_of_cauchy` 與 `cauchy_of_tendsTo` 組合 |

## 本章值得注意的 Lean 寫法

- **把假設當函式用**：`hu (half ε) (half_pos hε)`。因為 `SeqTendsTo u L` 展開後是 `∀ ε, 0 < ε → ∃ N, …`，在 Lean 裡「∀」和「→」都是函式，所以直接把 `ε` 和 `0 < ε` 的證明當引數傳進去。
- **`obtain ⟨N, hN⟩ := …`**：把「存在」拆開，得到見證 `N` 和性質 `hN`（見第 1 章）。`obtain ⟨x, ⟨N, hxN⟩, hx⟩` 是巢狀拆解。
- **用 `N1 + N2` 當共同起點**：要同時滿足 `n ≥ N1` 和 `n ≥ N2`，取 `N1 + N2` 比取 `max` 省事，之後兩個條件都能用 `by omega` 自動證明（`omega` 解自然數線性算術）。
- **`grind [abs]`**：本庫處理絕對值不等式的萬用招，把 `abs` 展開成 `if` 後分情況做線性推理。
- **`refine ⟨L, fun ε hε => ?_, hub⟩`**：`refine` 和 `exact` 一樣給出答案，但允許留下 `?_` 空格，空格會變成新的目標。
- **`by_contra fun hno => ?_`**：反證法。本庫在檔頭寫 `attribute [local instance] Classical.propDecidable`，讓每個命題都「可判定」，古典的反證法就能用。
- **`Classical.choose` / `Classical.choose_spec`**：從存在性證明中取出一個見證，以及見證滿足的性質；本章用它對每個 `n` 挑一個壞點，構造出一整個數列。
- **`let S : Set Real := fun v => ∃ n, v = u n`**：本庫的集合就是「元素 → `Prop`」的函式，`v ∈ S` 就是 `S v`。
- **`noncomputable def`**：`runMax` 用到有序域上的 `max`，無法執行，所以標成 `noncomputable`。
- **`rwa [...] at h1`**：`rw` 改寫 `h1` 之後，自動用 `assumption` 收尾（「rw + assumption」）。
- **`simp only [neg_neg] at h`**：在 `antitone_convergence` 裡把 `−(−uₙ)` 化回 `uₙ`；`simp only` 只用列出的改寫規則。
- **`show …`**：把目標重新寫成「定義上相等但比較好讀」的形式，例如把 `SeqTendsTo` 展開後的 `abs ((fun n => …) n - L)` 寫成 `abs (u n + v n - (L + M))`，讓 `grind` 好處理。
- **`(u := fun n => -u n)`**：呼叫定理時用「具名引數」指定隱式參數 `u` 的值。

## 小結

本章用 ε-N 定義了數列極限與 Cauchy 數列，證明了極限的基本代數、夾擠定理，以及三個依賴實數完備性的大定理：單調收斂定理、Bolzano–Weierstrass（聚點形式）與 Cauchy 判準；並以 `continuousAt_iff_seq` 把數列極限和第 13 章的函數極限接起來。整個證明只用到第 12 章的 `completeness` 公理，沒有新增公理。

直接 `import Minilib.Sequence` 的模組有第 18 章（`Series`，級數）、第 80 章（`Topology`）、第 87 章（`NormedSpace`）、第 117 章（`HeineBorelCover`）與第 162 章（`DiscreteProb`）；透過第 18 章，指數函數、積分、測度等大量後續章節都間接用到本章結果。
