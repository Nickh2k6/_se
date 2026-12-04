# 第 14 章　RealAnalysis：實數完備性帶來的大定理（IVT、EVT、MVT）

> 原始檔：`Minilib/RealAnalysis.lean`（約 585 行）　依賴：`Real`（第 12 章）、`Limits`（第 13 章）　新增公理：無（但用到第 12 章的 `completeness` 公理）

## 本章重點

這一章證明大一微積分裡「看起來顯然、但證明需要實數完備性」的那批大定理：**中間值定理（IVT）**、**極值定理（EVT）**、**Rolle 定理**、**均值定理（MVT）** 與它的推論（導數正負決定單調、導數為零則常數），再加上 Cauchy 均值定理、**L'Hôpital 法則**、二階 Taylor 定理、`(xⁿ)' = n·xⁿ⁻¹`、Darboux 定理、一維不動點定理、**Heine–Cantor 定理**（閉區間上連續 ⇒ 均勻連續）。

第 13 章的極限與導數對任何有序域都成立，但本章的定理在有理數 ℚ 上是**錯的**（例如 `x² − 2` 在 `[0, 2]` 上由負變正，但在 ℚ 裡找不到零點）。差別就在**完備性**：第 12 章的公理 `completeness`（非空、有上界的實數集合一定有最小上界）。本章是整個函式庫中**唯一**直接用這條公理推出分析定理的地方。

招牌定理：`IVT`（中間值定理，示範「取上確界再兩邊夾」的套路）、`interval_induction`（區間歸納原理，本章自創的萬用工具，EVT 與 Heine–Cantor 都靠它）、`rolle`（Rolle 定理，MVT 與後面所有推論的源頭）。

## 數學背景

### 完備性與上確界

**上界**：若集合 `S` 中每個元素都 `≤ B`，就說 `B` 是 `S` 的上界。**上確界**（supremum，又叫最小上界，記作 `sup S`）是所有上界中最小的那一個。

例如 `S = {x ∈ ℚ | x² < 2}` 在 ℚ 裡**沒有**最小上界（√2 不是有理數）；實數的完備性公理保證這種「洞」不存在：

```
axiom completeness (s : Set Real) :
    (∃ x, x ∈ s) → (∃ b, ∀ x ∈ s, x ≤ b) →
    ∃ L, (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)
```

結論的兩部分：`L` 是上界（`∀ x ∈ s, x ≤ L`），而且比任何上界都小（`∀ b, … → L ≤ b`）。

一個好用的推論（第 12 章 `exists_lt_of_sup`，**上確界刻劃**）：對任何 `ε > 0`，`S` 裡有一個元素 `x` 滿足 `sup S − ε < x`。也就是說，「從上確界往左一點點，一定碰得到 `S` 的元素」——否則 `sup S − ε` 也是上界，比 `sup S` 還小，矛盾。

### 為什麼用上確界證 IVT

**中間值定理**：`f` 在 `[a, b]` 上連續，`f(a) ≤ c ≤ f(b)`，則有 `x ∈ [a, b]` 使 `f(x) = c`。

紙筆證明：令 `S = {x ∈ [a, b] | f(x) ≤ c}`，`s = sup S`。然後證明 `f(s) > c` 和 `f(s) < c` 都不可能：
- 若 `f(s) > c`：由連續，`s` 附近的 `f` 都 `> c`；但上確界刻劃說 `s` 左邊附近有 `S` 的點（`f ≤ c`），矛盾。
- 若 `f(s) < c`：由連續，`s` 右邊附近的 `f` 都 `< c`，那些點也在 `S` 裡，但它們比 `s` 大，跟「`s` 是上界」矛盾。

### 區間歸納原理（本庫的特色工具）

EVT 和 Heine–Cantor 的傳統證明通常用「有限覆蓋」（Heine–Borel）或「Bolzano–Weierstrass」（有界數列有收斂子列），這兩者都要先建立不少理論。本庫改用一個比較少見、但非常直接的原理：

> **區間歸納原理**：設 `P` 是關於實數的性質。若
> 1. `P(a)` 成立；
> 2. 對 `[a, b]` 中每個 `s`，都有 `δ > 0`，使得「只要 `P` 在 `s` 左邊 `(s − δ, s]` 的某點成立，`P` 就在 `[s, s + δ)`（不超過 `b`）全部成立」，
>
> 那麼 `P(b)` 成立。

可以想成「實數版的數學歸納法」：自然數的歸納是「一步一步往右走」，這裡是「每一點都能往右延伸一小段」。證明也是取上確界：令 `s = sup{x ∈ [a, b] | P(x)}`，由條件 2 和上確界刻劃，`P` 可以延伸過 `s`，除非 `s = b`。

用法（以 EVT 前半「連續 ⇒ 有上界」為例）：令 `P(x)` =「`f` 在 `[a, x]` 上有上界」。`P(a)` 顯然成立；在每點 `s`，連續性給出「`s` 附近 `f` 有上界」，把它和 `[a, x]` 的上界取 `max`，就延伸到 `[a, t]`。

### EVT、Rolle、MVT

- **極值定理（EVT）**：`[a, b]` 上的連續函數取得最大值。先用上面的方法證明有上界，再令 `M = sup f([a, b])`。若 `M` 取不到，則每點都有 `f(x) < M`，再用一次區間歸納（這次要求上界「嚴格小於 `M`」）得到整體上界 `C < M`，與 `M` 是最小上界矛盾。
- **Rolle 定理**：`g` 在 `[a, b]` 連續、在 `(a, b)` 可微、`g(a) = g(b)`，則 `(a, b)` 中有一點 `c` 使 `g'(c) = 0`。證明：最大值或最小值總有一個在內部（否則 `g` 是常數），用 Fermat 引理（第 13 章）。
- **均值定理（MVT）**：存在 `c ∈ (a, b)` 使 `f'(c) = (f(b) − f(a))/(b − a)`。證明：對 `g(x) = f(x) − kx`（`k` 是割線斜率）用 Rolle。

### 均勻連續

`f` 在每一點連續時，`δ` 可以隨點 `x` 而變。**均勻連續**（uniform continuity）是說：同一個 `δ` 對整個區間的所有點都有效。例如 `1/x` 在 `(0, 1]` 上連續但不均勻連續（越靠近 0，`δ` 要越小）。**Heine–Cantor 定理**說：在**閉區間**上，連續就自動均勻連續。這是之後證明「連續函數可積分」的關鍵（第 57 章 `Integral`）。

## 定義與符號

本章只有一個新定義：

```lean
/-- 在 `[a,b]` 上**均勻連續**：同一個 `δ` 對區間內所有點都有效。 -/
def UniformContinuousOn (f : Real → Real) (a b : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
    abs (x - y) < δ → abs (f x - f y) < ε
```

- 對每個 `ε > 0`，存在 `δ > 0`，使得區間內**任意兩點** `x, y` 只要相距 `< δ`，函數值就相距 `< ε`。
- 跟第 13 章 `ContinuousAt` 的差別：那邊是先固定點 `a` 再找 `δ`；這邊 `δ` 找到之後才任選 `x, y`。

其餘沿用第 13 章的 `TendsTo`、`HasDerivAt`、`ContinuousAt`、`ContinuousOn`，以及第 12 章的 `Real`、`completeness`、`exists_lt_of_sup`、`natCast`。`Set Real` 是第 11 章定義的 `Real → Prop`（集合就是「判斷元素是否屬於它」的函數），所以 `let S : Set Real := fun x => …` 就是用一個條件定義一個集合。

注意：本章所有定理都只對 `Real` 成立（不再是一般的有序域 `F`），因為需要 `completeness`。

## 招牌定理精講

### 定理：`RealAnalysis.IVT`（中間值定理）

- **Lean 敘述**：

```lean
theorem IVT {f : Real → Real} {a b c : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hfa : f a ≤ c) (hfc : c ≤ f b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f x = c := by
```

- **白話翻譯**：
  - `hab`：區間 `[a, b]` 非空。
  - `hcont`：`f` 在 `[a, b]` 每一點連續。
  - `hfa`、`hfc`：`c` 介於 `f(a)` 與 `f(b)` 之間（這版本要求 `f(a) ≤ c ≤ f(b)`，即「由下往上」；反方向可以對 `−f` 套用）。
  - 結論：`[a, b]` 中有一點 `x` 使 `f(x) = c`。

- **證明思路**：如「數學背景」所述，取 `s = sup{x ∈ [a,b] | f(x) ≤ c}`，分兩步證明 `f(s) ≤ c` 與 `c ≤ f(s)`，最後由反對稱性得 `f(s) = c`。

- **Lean 證明逐段解說**：

```lean
  let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧ f x ≤ c
  have hSne : ∃ x, x ∈ S := ⟨a, le_refl a, hab, hfa⟩
  have hSbd : ∃ B, ∀ x ∈ S, x ≤ B := ⟨b, fun x hx => hx.right.left⟩
  obtain ⟨s, hs⟩ := completeness S hSne hSbd
  have hSA : a ≤ s := hs.left a ⟨le_refl a, hab, hfa⟩
  have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
```
定義集合 `S`，證明它非空（`a ∈ S`）、有上界（`b`），然後呼叫完備性公理拿到上確界 `s` 與性質 `hs`。`hs.left` 是「`s` 是上界」，`hs.right` 是「`s` 是最小的上界」。由此 `a ≤ s`（因為 `a ∈ S`）且 `s ≤ b`（因為 `b` 是上界）。`hx.right.left` 是把 `a ≤ x ∧ x ≤ b ∧ f x ≤ c` 拆出中間那項：`∧` 是右結合的，所以這其實是 `a ≤ x ∧ (x ≤ b ∧ f x ≤ c)`。

```lean
  have hfsle : f s ≤ c := by
    refine le_of_not_lt fun hcfs => ?_
    obtain ⟨δ, hδ, hc⟩ := hcont s hSA hSB (f s - c) (sub_pos hcfs)
    obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_sup hδ hSne hSbd hs
    have hfx : f x ≤ c := hxS.right.right
    have := hs.left x hxS
    have hxne : x ≠ s := fun h => by rw [h] at hfx; exact lt_irrefl _ (lt_of_lt_of_le hcfs hfx)
    have := hc x hxne (by show abs (x - s) < δ; grind [abs])
    grind [abs]
```
第一步「`f(s) > c` 不可能」：
- `le_of_not_lt`：要證 `f s ≤ c`，改證「`c < f s` 會導致矛盾」。`hcfs : c < f s`。
- `hcont s hSA hSB` 是「`f` 在 `s` 連續」，也就是一個 `TendsTo`，可以直接餵 `ε = f s − c` 拿到 `δ`。這正是第 13 章講的「使用 `TendsTo` 假設」。
- `exists_lt_of_sup`：在 `S` 中找 `x` 使 `s − δ < x`。
- `x ≤ s`（`s` 是上界）且 `x ≠ s`（否則 `f s ≤ c`，與 `c < f s` 矛盾），所以 `|x − s| < δ`，連續性給出 `|f x − f s| < f s − c`，展開就是 `f x > c`，和 `f x ≤ c` 矛盾——最後一步由 `grind [abs]` 完成。

```lean
  have hcfsle : c ≤ f s := by
    refine le_of_not_lt fun hfsc => ?_
    obtain ⟨δ, hδ, hc⟩ := hcont s hSA hSB (c - f s) (sub_pos hfsc)
    have hsb : s < b := ⟨hSB, fun h => by rw [h] at hfsc; exact lt_irrefl _ (lt_of_lt_of_le hfsc hfc)⟩
    have hm : 0 < min (b - s) δ := lt_min (sub_pos hsb) hδ
    have := half_pos hm
    have := half_lt_self hm
    have := min_le_left (b - s) δ
    have := min_le_right (b - s) δ
    obtain ⟨x, hx⟩ : ∃ x, x = s + half (min (b - s) δ) := ⟨_, rfl⟩
    have := hc x (by grind) (by show abs (x - s) < δ; grind [abs])
    have := hs.left x ⟨by grind, by grind, by grind [abs]⟩
    grind
```
第二步「`f(s) < c` 不可能」：
- 先證 `s < b`：若 `s = b`，則 `f b = f s < c ≤ f b`，矛盾。注意本庫 `<` 是 `≤ ∧ ≠`，所以用 `⟨hSB, …⟩` 直接組出 `s < b`。
- 取 `x = s + min(b − s, δ)/2`，它在 `(s, b]` 裡且離 `s` 不到 `δ`。`obtain ⟨x, hx⟩ : ∃ x, x = … := ⟨_, rfl⟩` 是「給一個式子取名字」的小技巧，讓 `grind` 把 `x` 當成單一變數處理。
- 連續性給 `|f x − f s| < c − f s`，所以 `f x < c`，`x ∈ S`，於是 `x ≤ s`（`hs.left`）；但 `x > s`，`grind` 得出矛盾。

```lean
  exact ⟨s, hSA, hSB, le_antisymm (f s) c hfsle hcfsle⟩
```
兩個不等式合起來就是 `f s = c`（`le_antisymm`：`x ≤ y` 且 `y ≤ x` ⇒ `x = y`）。

### 定理：`RealAnalysis.interval_induction`（區間歸納原理）

- **Lean 敘述**：

```lean
theorem interval_induction {a b : Real} (hab : a ≤ b) (P : Real → Prop) (h0 : P a)
    (hstep : ∀ s, a ≤ s → s ≤ b → ∃ δ, 0 < δ ∧
      ∀ x, s - δ < x → x ≤ s → a ≤ x → P x → ∀ t, s ≤ t → t ≤ b → t < s + δ → P t) :
    P b := by
```

- **白話翻譯**：
  - `P : Real → Prop`：任意一個關於實數的性質。
  - `h0`：起點 `P(a)` 成立。
  - `hstep`：對 `[a, b]` 中每個 `s` 有 `δ > 0`，使得：若某個 `x ∈ (s − δ, s]`（且 `x ≥ a`）滿足 `P`，則所有 `t ∈ [s, s + δ)`（且 `t ≤ b`）都滿足 `P`。
  - 結論：終點 `P(b)` 成立。

- **證明思路**：
  1. 令 `S = {x ∈ [a, b] | P(x)}`，它含 `a`、以 `b` 為上界，取 `s = sup S`，`a ≤ s ≤ b`。
  2. 在 `s` 用 `hstep` 得 `δ`；由上確界刻劃，`S` 中有 `x > s − δ`，而 `x ≤ s`。於是 `P` 在 `[s, s + δ) ∩ [s, b]` 全部成立。
  3. 若 `s < b`，取 `t = min(b, s + δ/2) > s`，`P(t)` 成立所以 `t ∈ S`，但 `t > s = sup S`，矛盾。所以 `s = b`。
  4. 再用第 2 步，`t = b` 也滿足 `P`。

- **Lean 證明逐段解說**：

```lean
  let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧ P x
  have haS : a ∈ S := ⟨le_refl a, hab, h0⟩
  have hSne : ∃ x, x ∈ S := ⟨a, haS⟩
  have hSbd : ∃ B, ∀ x ∈ S, x ≤ B := ⟨b, fun x hx => hx.right.left⟩
  obtain ⟨s, hs⟩ := completeness S hSne hSbd
  have hSA : a ≤ s := hs.left a haS
  have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
```
和 IVT 開頭一模一樣的「建集合、取上確界」樣板。（步驟 1）

```lean
  obtain ⟨δ, hδ, hst⟩ := hstep s hSA hSB
  obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_sup hδ hSne hSbd hs
  have hext := hst x hxlt (hs.left x hxS) hxS.left hxS.right.right
  have hsδ : s < s + δ := lt_add_of_pos hδ
```
`hext : ∀ t, s ≤ t → t ≤ b → t < s + δ → P t`，也就是 `P` 已經延伸到 `s` 的右邊。（步驟 2）

```lean
  have hbs : b ≤ s := by
    refine by_contra fun hnot => ?_
    have := half_pos hδ
    have := half_lt_self hδ
    have hst' : s < min b (s + half δ) := lt_min (lt_of_not_ge hnot) (by grind)
    have hPt := hext _ (le_of_lt hst') (min_le_left _ _)
      (lt_of_le_of_lt (min_le_right _ _) (by grind))
    have := hs.left _ ⟨le_trans _ _ _ hSA (le_of_lt hst'), min_le_left _ _, hPt⟩
    grind
```
反證 `b ≤ s`：令 `t = min b (s + δ/2)`，證明 `s < t`、`P t`，於是 `t ∈ S` 而得 `t ≤ s`（`hs.left`），最後 `grind` 發現 `s < t ≤ s` 的矛盾。（步驟 3）

```lean
  exact hext b hSB (le_refl b) (lt_of_le_of_lt hbs hsδ)
```
`s = b`，所以 `b < s + δ`，`hext` 給出 `P b`。（步驟 4）

**應用**：`bound_extend` 把 `P x` 取成「`∃ B, good B ∧ ∀ y ∈ [a, x], f y ≤ B`」，其中 `good` 是一個可調的條件：
- `continuousOn_bddAbove`（連續 ⇒ 有上界）取 `good = fun _ => True`（任何上界都行），局部上界來自第 13 章的 `continuousAt_local_bound`。
- `EVT` 取 `good = (· < M)`（上界要嚴格小於 `M`），局部上界來自第 13 章的 `continuousAt_gap`。兩者都需要「`good` 對 `max` 封閉」，前者顯然，後者用 `max_lt`。
- `heine_cantor` 則把 `P x` 取成「在 `[a, x]` 上存在共同的 `δ`」。

### 定理：`RealAnalysis.rolle`（Rolle 定理）

- **Lean 敘述**：

```lean
theorem rolle {g g' : Real → Real} {a b : Real}
    (hab : a < b) (hcont : ContinuousOn g a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt g x (g' x))
    (hend : g a = g b) :
    ∃ c, a < c ∧ c < b ∧ g' c = 0 := by
```

- **白話翻譯**：
  - `g'`：一個**函數**，代表 `g` 的導函數；`hdiff` 說在每個內點 `x`，`g` 的導數就是 `g' x`。（本庫的導數是「關係」，所以把導函數當成另一個參數給進來。）
  - `hcont`：`g` 在閉區間連續；`hend`：兩端點函數值相等。
  - 結論：有內點 `c` 使 `g'(c) = 0`。

- **證明思路**：用 EVT 取最大值點 `xM`、最小值點 `xm`。
  1. 若 `g(a) < g(xM)`：最大值嚴格大於端點值，所以 `xM` 不是端點，是內點；局部最大＋Fermat ⇒ `g'(xM) = 0`。
  2. 若 `g(xm) < g(a)`：同理 `xm` 是內點，對 `−g` 用 Fermat。
  3. 兩者都不成立：最大值 = 最小值 = `g(a)`，`g` 在 `[a, b]` 上是常數；取中點 `c`，直接證明 `g` 在 `c` 的導數是 `0`，再由導數（極限）唯一得 `g'(c) = 0`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨xM, haM, hMb, hM⟩ := EVT hab.left hcont
  obtain ⟨xm, ham, hmb, hm⟩ := EVT_min hab.left hcont
  have := hM a (le_refl a) (le_of_lt hab)
  have := hm a (le_refl a) (le_of_lt hab)
```
`hab.left` 從 `a < b`（即 `a ≤ b ∧ a ≠ b`）取出 `a ≤ b`。

```lean
  by_cases hmax : g a < g xM
  · have hxMa : a < xM := ⟨haM, fun h => by rw [← h] at hmax; exact lt_irrefl _ hmax⟩
    have hxMb : xM < b := ⟨hMb, fun h => by rw [h, ← hend] at hmax; exact lt_irrefl _ hmax⟩
    exact ⟨xM, hxMa, hxMb, fermat (local_max_of_global hxMa hxMb hM rfl) (hdiff xM hxMa hxMb)⟩
```
情況 1：證 `xM ≠ a`、`xM ≠ b`（否則 `g a < g a`），然後 `local_max_of_global`（第 13 章）把全域最大轉成局部最大，丟給 `fermat`。

```lean
  by_cases hmin : g xm < g a
  · have hxma : a < xm := ⟨ham, fun h => by rw [← h] at hmin; exact lt_irrefl _ hmin⟩
    have hxmb : xm < b := ⟨hmb, fun h => by rw [h, hend] at hmin; exact lt_irrefl _ hmin⟩
    have hz := fermat (local_max_of_global (f := fun y => -g y) hxma hxmb
      (fun y hay hyb => neg_le_neg (hm y hay hyb)) rfl) (deriv_neg (hdiff xm hxma hxmb))
    exact ⟨xm, hxma, hxmb, by grind⟩
```
情況 2：`−g` 在 `xm` 取最大值，`deriv_neg` 給出 `−g` 的導數是 `−g'(xm)`，Fermat 得 `−g'(xm) = 0`，`grind` 推出 `g'(xm) = 0`。

```lean
  have hconst : ∀ y, a ≤ y → y ≤ b → g y = g a := fun y hay hyb => by
    have := hM y hay hyb; have := hm y hay hyb; grind
  -- …（省略：定義中點 c = a + (b − a)/2 並證明 a < c < b）
  have hzero : HasDerivAt g c 0 := by
    intro ε hε
    refine ⟨min (c - a) (b - c), lt_min (sub_pos hca) (sub_pos hcb), fun x _ hd => ?_⟩
    -- …（省略：記下 min 的兩個不等式）
    change abs (x - c) < _ at hd
    have hgx := hconst x (by grind [abs]) (by grind [abs])
    have hgc := hconst c (le_of_lt hca) (le_of_lt hcb)
    change abs ((g x - g c) / (x - c) - 0) < ε
    rw [hgx, hgc, Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]; grind [abs]
  exact ⟨c, hca, hcb, lim_unique (hdiff c hca hcb) hzero⟩
```
情況 3：`¬(g a < g xM)` 且 `g xM ≥ g a`，所以最大值就是 `g a`；同理最小值也是，`g` 為常數（`hconst`）。接著**直接用 ε-δ 定義**證明 `HasDerivAt g c 0`：取 `δ = min(c − a, b − c)` 讓 `x` 留在區間內，差商分子 `g x − g c = 0`。`change … at hd` 把 `dist x c` 換成依定義相等的 `abs (x - c)`（第 13 章 `dist_eq_abs`）。最後 `lim_unique`（極限唯一）比較 `hdiff` 給的導數 `g' c` 和剛證的 `0`。

**延伸：`MVT` 只是 Rolle 的一次套用**：

```lean
theorem MVT {f f' : Real → Real} {a b : Real}
    (hab : a < b) (hcont : ContinuousOn f a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt f x (f' x)) :
    ∃ c, a < c ∧ c < b ∧ f' c = (f b - f a) / (b - a) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (f b - f a) / (b - a) := ⟨_, rfl⟩
  have hkm : k * (b - a) = f b - f a := by
    rw [hk]; exact div_mul_cancel _ _ (Ne.symm (sub_pos hab).right)
  obtain ⟨c, hac, hcb, hc⟩ := rolle (g := fun x => f x - k * x) (g' := fun x => f' x - k) hab
    (fun x hax hxb => continuousAt_sub (hcont x hax hxb) (continuousAt_const_mul k (continuousAt_id x)))
    (fun x hax hxb => deriv_eq_of (deriv_sub (hdiff x hax hxb) (deriv_const_mul k (deriv_id x)))
      (by grind))
    (by show f a - k * a = f b - k * b; grind)
  exact ⟨c, hac, hcb, by rw [← hk]; exact sub_eq_zero hc⟩
```
把割線斜率取名 `k`，對 `g(x) = f(x) − kx`（導函數 `f'(x) − k`）用 Rolle：連續性由第 13 章的 `continuousAt_sub`／`const_mul`／`id` 組出；導數由 `deriv_sub`、`deriv_const_mul`、`deriv_id` 組出（得到 `f' x − k * 1`，用 `deriv_eq_of` 加 `grind` 改寫成 `f' x − k`）；端點相等 `g(a) = g(b)` 等價於 `k(b − a) = f(b) − f(a)`，交給 `grind`（`hkm` 已在環境中）。最後 `f'(c) − k = 0` ⇒ `f'(c) = k`。

這個「**用第 13 章的求導法則像積木一樣組出導數，再丟給 Rolle**」的模式，在本章的 `cauchy_mvt`、`taylor2`、`darboux` 一再出現。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `bound_extend` | 每點附近有「好」上界、好上界對 `max` 封閉 ⇒ 整個 `[a,b]` 有好上界 | `interval_induction`，`P x` =「`[a,x]` 上有好上界」 |
| `continuousOn_bddAbove` | 閉區間上的連續函數有上界 | `bound_extend` 取 `good = True`，配 `continuousAt_local_bound` |
| `EVT` | **極值定理**：閉區間上的連續函數取得最大值 | 取值域上確界 `M`；若取不到，用 `bound_extend`（`good = (· < M)`）得更小上界，矛盾 |
| `EVT_min` | 也取得最小值 | 對 `−f` 用 `EVT` |
| `MVT` | **均值定理** `f'(c) = (f(b) − f(a))/(b − a)` | 對 `f(x) − kx` 用 Rolle（見上） |
| `continuousOn_sub` | `[a,b]` 上連續 ⇒ 子區間 `[x,y]` 上連續 | 直接由定義 |
| `mvt_sub` | 子區間上的乘法形式 `f(y) − f(x) = f'(c)(y − x)` | `MVT` 加 `div_mul_cancel` |
| `monotone_of_deriv_nonneg` | 導數 `≥ 0` ⇒ 遞增 | `mvt_sub`，`f'(c)(y − x) ≥ 0` |
| `strictMono_of_deriv_pos` | 導數 `> 0` ⇒ 嚴格遞增 | `mvt_sub`，`mul_pos` |
| `const_of_deriv_zero` | 導數恆為 0 ⇒ 常數 | `mvt_sub`，右邊為 0 |
| `cauchy_mvt` | **Cauchy 均值定理** `(f(b) − f(a))g'(c) = (g(b) − g(a))f'(c)` | 對 `(f(b) − f(a))g − (g(b) − g(a))f` 用 Rolle |
| `lhopital_right`、`lhopital_left` | `a` 的右（左）側：`f(x)/g(x) = f'(c)/g'(c)`，`c` 在 `a`、`x` 之間，且 `g(x) ≠ 0` | `g(x) ≠ 0` 用 Rolle 反證，等式用 `cauchy_mvt` |
| `lhopital` | **L'Hôpital 法則（0/0 型）**：`f(a) = g(a) = 0`、`f'/g' → L` ⇒ `f/g → L` | 對每個 `x` 找到介於中間的 `c`，`f(x)/g(x) = f'(c)/g'(c)`，`|c − a| < |x − a| < δ` |
| `taylor2` | **二階 Taylor（Lagrange 餘項）**：`2(f(x) − f(a) − f'(a)(x − a)) = f''(ξ)(x − a)²` | 對 `g(t) = f(x) − f(t) − f'(t)(x − t) − M(x − t)²` 用 Rolle，`g'(t) = (x − t)(2M − f''(t))` |
| `deriv_npow` | `(xⁿ)' = n·xⁿ⁻¹` | 對 `n` 歸納，`xⁿ⁺¹ = xⁿ·x` 用乘積法則 |
| `lt_right_of_deriv_neg` | `g'(a) < 0` ⇒ `a` 右邊某點 `g(t) < g(a)` | `tendsTo_eventually_pos` 讓差商在附近為負，再乘回 `t − a` |
| `lt_left_of_deriv_pos` | `g'(b) > 0` ⇒ `b` 左邊某點 `g(t) < g(b)` | 對稱版本 |
| `darboux` | **Darboux 定理**：導函數有中間值性質（`f'(a) < c < f'(b)` ⇒ 某點 `f'(x) = c`），即使 `f'` 不連續 | `g = f − cx` 的最小值不在兩端（上兩條），Fermat |
| `fixed_point` | **一維不動點定理**：連續 `f : [a,b] → [a,b]` 有不動點 | 對 `x − f(x)` 用 IVT（`c = 0`） |
| `near_pair` | Heine–Cantor 的幾何小引理：兩點都落在 `(s − 2d, s + 2d)` | `constructor <;> grind [abs]` |
| `heine_cantor` | **Heine–Cantor**：閉區間上連續 ⇒ 均勻連續 | `interval_induction`，`P x` =「`[a,x]` 上有共同 `δ`」；在 `s` 附近經由 `f(s)` 以 `ε/2 + ε/2` 估計 |

## 本章值得注意的 Lean 寫法

- **`let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧ P x`**：在證明中用「條件」定義集合。因為 `Set Real` 就是 `Real → Prop`，`x ∈ S` 依定義就是 `S x`，即那串條件，所以可以用 `⟨le_refl a, hab, h0⟩` 直接證明 `a ∈ S`。

- **`hs.left`、`hs.right`、`hx.right.left`**：`∧` 的證明是一個「配對」，`.left`／`.right` 取出左右兩邊。`A ∧ B ∧ C` 是 `A ∧ (B ∧ C)`，所以取 `B` 要寫 `.right.left`、取 `C` 要寫 `.right.right`。

- **`le_of_not_lt fun h => ?_`**：要證 `x ≤ y`，改成「假設 `y < x` 推出矛盾」。這是實數證明中很常見的反證寫法（另一個是 `by_contra`）。

- **`obtain ⟨x, hx⟩ : ∃ x, x = 式子 := ⟨_, rfl⟩`**：給一個複雜式子取一個新名字 `x`，並記住等式 `hx`。好處是 `grind` 會把 `x` 當成原子變數，搭配 `hx` 推理，比直接處理長式子穩定。

- **`(f := fun y => -g y)`、`(g := …) (g' := …)`**：呼叫定理時用**具名參數**指定隱式參數。Rolle 的 `g`、`g'` 是隱式的（大括號），Lean 無法從目標猜出你要對哪個函數用 Rolle，所以要明講。

- **`(· < M)`**：`fun B => B < M` 的簡寫，`·` 代表參數的位置。

- **`change 新目標` / `change … at h`**：和 `show` 類似，把目標（或假設 `h`）換成依定義相等的寫法。本章用來把 `dist x c` 換成 `abs (x - c)`、把 `(fun x => …) x` 展開。

- **`induction n with | zero => … | succ n ih => …`**（`deriv_npow`）：對自然數歸納，`ih` 是歸納假設。裡面又用 `cases n with | zero | succ m` 處理 `n − 1` 在 `n = 0` 時的自然數減法（`0 − 1 = 0`）。

- **`constructor <;> grind [abs]`**（`near_pair`）：`constructor` 把 `A ∧ B` 拆成兩個目標，`<;>` 表示「對產生的**每一個**目標都執行後面的策略指令」。

- **`refine ⟨half δ0, hd, fun x hxlt _ _ ⟨δx, hδx, hbx⟩ t _ _ htlt => ?_⟩`**（`heine_cantor`）：在 `fun` 的參數位置直接用 `⟨…⟩` 拆開存在量詞，相當於先 `intro` 再 `obtain`。底線 `_` 表示「這個假設用不到，不取名字」。

- **`cases Field.mul_eq_zero _ _ hξ with | inl h => … | inr h => …`**（`taylor2`）：「`xy = 0` ⇒ `x = 0` 或 `y = 0`」，再分情況；`absurd h hxξ` 由 `h : P` 與 `hxξ : ¬P` 得到任何結論。

## 小結

本章用一條完備性公理推出了一學期微積分的所有「存在性」大定理。兩個主要技巧：**取上確界後兩邊夾**（IVT、區間歸納原理），以及**把求導法則當積木組出輔助函數的導數，再套 Rolle**（MVT、Cauchy MVT、Taylor、L'Hôpital、Darboux）。

直接使用本章的模組很多：第 15 章（`Sqrt`，用 IVT 定義平方根）、第 52 章（`Calculus`）、第 53 章（`InverseFun`）、第 55 章（`Convex`）、第 57 章（`Integral`，用 Heine–Cantor）、第 60 章（`Exp`）、第 80 章（`Topology`）、第 149 章（`PolyCalculus`）、第 155 章（`VectorCalculus`）等。
