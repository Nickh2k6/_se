# 第 85 章　MetricCompact：度量空間的序列緊緻、完全有界與完備

> 原始檔：`Minilib/MetricCompact.lean`（約 126 行）　依賴：`ProdTop`（第 84 章；間接用到第 81–83 章與實數相關各章）　新增公理：無

## 本章重點

這一章把舞台從「一般拓樸空間」換到**度量空間**（有距離函數的空間），並研究**序列緊緻**（每個序列都有收斂子序列）。兩個招牌定理：

1. **`seqCompact_totBdd`**：序列緊緻 ⇒ **完全有界**（對任何 `ε > 0`，都能用有限多個半徑 `ε` 的球蓋住整個集合）。
2. **`seqCompact_complete`**：序列緊緻 ⇒ **完備**（集合裡的 Cauchy 序列都收斂到集合裡的點）。

這兩個性質是「度量空間中緊緻 ⟺ 完備且完全有界」這個經典刻劃的一半，也是後面第 86 章（`UrysohnMetric`）的基礎設定：那裡沿用本章定義的度量空間 `MetricSp`。

## 數學背景

### 度量空間

**度量空間**（metric space）是一個集合 `X` 加上距離函數 `d : X × X → ℝ`，滿足：
- `d(x, x) = 0`；
- 對稱：`d(x, y) = d(y, x)`；
- 三角不等式：`d(x, z) ≤ d(x, y) + d(y, z)`。

從這三條可以推出 `d(x, y) ≥ 0`（本章 `d_nonneg`）。注意：本庫的定義**沒有**要求「`d(x, y) = 0` ⇒ `x = y`」，所以嚴格說它是**偽度量**（pseudometric）；但本章的定理都不需要這條。

### 收斂、Cauchy、序列緊緻、完全有界

- **收斂**：`u_n → L` 是說對每個 `ε > 0`，從某個 `N` 起都有 `d(u_n, L) < ε`。
- **Cauchy 序列**：項與項之間越來越近——對每個 `ε > 0`，從某個 `N` 起任兩項 `d(u_m, u_n) < ε`。
- **子序列**：挑出 `u_{φ(0)}, u_{φ(1)}, …`，其中 `φ` 嚴格遞增。
- **序列緊緻**：`K` 中的每個序列都有子序列收斂到 `K` 中某點。例：`[0, 1]` 是（Bolzano–Weierstrass 定理）；`(0, 1]` 不是（`1/n` 的子序列都收斂到 `0 ∉ (0,1]`）。
- **完全有界**（totally bounded）：對每個 `ε > 0`，存在有限多個「球心」`c₁, …, c_k ∈ K`，使得 `K` 中每點都離某個球心不到 `ε`。直覺：不管網格多細，有限個點就能「代表」整個集合。

### 紙筆證明一：序列緊緻 ⇒ 完全有界

反證。假設對某個 `ε > 0`，沒有有限個 `ε`-球能蓋住 `K`。那麼**貪婪地**造序列：

- 隨便選 `x₀ ∈ K`；
- 已選 `x₀, …, x_{n−1}` 後，因為它們的 `ε`-球蓋不住 `K`，所以存在 `x_n ∈ K` 離它們每一個都至少 `ε`。

得到的序列任兩項距離 `≥ ε`。但序列緊緻說它有收斂子序列，收斂子序列的兩項（夠後面的話）都離極限 `< ε/2`，由三角不等式兩項距離 `< ε`，矛盾。

### 紙筆證明二：序列緊緻 ⇒ 完備

設 `u` 是 `K` 中的 Cauchy 序列。序列緊緻給出子序列 `u_{φ(n)} → L ∈ K`。要證 `u_n → L`：
- 取 `N₁` 讓 `n, m ≥ N₁` 時 `d(u_n, u_m) < ε/2`（Cauchy）；
- 取 `N₂` 讓 `k ≥ N₂` 時 `d(u_{φ(k)}, L) < ε/2`（子序列收斂）；
- 對 `n ≥ N₁ + N₂`，令 `k = N₁ + N₂`，因為 `φ(k) ≥ k`（嚴格遞增函數的性質），三角不等式給出 `d(u_n, L) ≤ d(u_n, u_{φ(k)}) + d(u_{φ(k)}, L) < ε/2 + ε/2 = ε`。

## 定義與符號

### `MetricSp`：度量空間

```lean
/-- **度量空間**。 -/
class MetricSp (X : Type) where
  d : X → X → Real
  d_self : ∀ x, d x x = 0
  d_comm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
```

這是一個**型別類別**（type class）：宣告「`X` 是度量空間」時，要提供距離 `d` 與三條性質的證明。之後只要寫 `[MetricSp X]`，Lean 就會自動找到這個結構（見第 1 章）。距離取值固定在本庫的實數 `Real`。

（第 13 章另有更一般的 `DistSpace X F`，距離可取值在任意有序域 `F`，但沒有附帶公理；本章的 `MetricSp` 則是附帶公理的版本。）

### `Conv`、`CauchyM`

```lean
/-- 收斂。 -/
def Conv (u : Nat → X) (L : X) : Prop := ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → d (u n) L < ε

/-- Cauchy。 -/
def CauchyM (u : Nat → X) : Prop := ∀ ε, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → d (u m) (u n) < ε
```

序列在 Lean 中就是函式 `u : Nat → X`。兩個定義就是上面數學背景的直接翻譯。

### `SeqCompact`

```lean
/-- **序列緊緻**。 -/
def SeqCompact (K : Set X) : Prop :=
  ∀ u : Nat → X, (∀ n, u n ∈ K) → ∃ φ : Nat → Nat, (∀ n, φ n < φ (n + 1)) ∧ ∃ L, L ∈ K ∧ Conv (fun n => u (φ n)) L
```

對 `K` 中的每個序列 `u`，存在嚴格遞增的 `φ`（用「每一步都變大」`φ n < φ (n+1)` 表示），以及 `K` 中的點 `L`，使子序列 `n ↦ u (φ n)` 收斂到 `L`。

### `TotBdd`

```lean
/-- **完全有界**：對每個 `ε`，`K` 被有限多個 `ε`-球覆蓋（球心在 `K` 中）。 -/
def TotBdd (K : Set X) : Prop :=
  ∀ ε, 0 < ε → ∃ L : List X, (∀ c, c ∈ L → c ∈ K) ∧ ∀ x, x ∈ K → ∃ c, c ∈ L ∧ d x c < ε
```

「有限多個球心」用串列 `L : List X` 表示，球心都在 `K` 中；`K` 中每點 `x` 都離某個球心 `c` 小於 `ε`。

## 招牌定理精講

### 定理：`Minilib.TopSp.MetricSp.seqCompact_totBdd`

- **Lean 敘述**：

```lean
theorem seqCompact_totBdd {K : Set X} (hK : SeqCompact K) : TotBdd K := by
```

- **白話翻譯**：在度量空間 `X` 中，序列緊緻的集合 `K` 一定完全有界。
- **證明思路**：反證＋貪婪構造（見「紙筆證明一」）。Lean 版本的難點在於「貪婪地遞迴選點」要怎麼寫成一個真正的函式。
- **Lean 證明逐段解說**：

**第一段：反證，並建立「還能再選一個點」的引理 `step`。**

```lean
  intro ε hε
  refine Classical.byContradiction fun hno => ?_
  -- 貪婪地取 `x₀, x₁, …`，每個離之前的點都 `≥ ε`
  have step : ∀ L : List X, (∀ c, c ∈ L → c ∈ K) → ∃ x, x ∈ K ∧ ∀ c, c ∈ L → ε ≤ d x c := fun L hL => by
    refine Classical.byContradiction fun h => hno ⟨L, hL, fun x hx => ?_⟩
    refine Classical.byContradiction fun h' => h ⟨x, hx, fun c hc => ?_⟩
    exact le_of_not_lt fun hlt => h' ⟨c, hc, hlt⟩
```

`Classical.byContradiction` 是反證法：假設結論不成立（`hno`：不存在有限 `ε`-網），要推出矛盾。

`step` 說：只要串列 `L` 的點都在 `K` 中，就能找到 `x ∈ K` 離 `L` 中每點都 `≥ ε`。它本身也用兩層反證：若找不到這樣的 `x`（`h`），那 `L` 就是一個 `ε`-網——對 `K` 中任一 `x`，若沒有 `c ∈ L` 離它 `< ε`（`h'`），則它離每個 `c` 都 `≥ ε`（`le_of_not_lt`：「不是 `<`」就是「反過來 `≤`」），與 `h` 矛盾。而「`L` 是 `ε`-網」又與 `hno` 矛盾。

**第二段：用遞迴把「已選的點」做成串列序列 `pts`。**

```lean
  -- 以前綴清單遞迴
  let pts : Nat → List X := fun n => Nat.rec [] (fun _ L => if h : (∀ c, c ∈ L → c ∈ K) then
    Classical.choose (step L h) :: L else L) n
```

`pts n` 是「前 `n` 步選出的點」組成的串列（最新的在最前面）：

- `pts 0 = []`；
- `pts (n+1) = (新選的點) :: pts n`，其中新點是 `Classical.choose (step L h)`——從 `step` 給的「存在」中**取出**一個具體的點。

`Nat.rec` 是自然數上最原始的遞迴子：給初值和「從第 `n` 步到第 `n+1` 步」的規則。因為 `step` 需要「`L ⊆ K`」的證明 `h` 才能用，這裡用 `if h : … then … else …`（**依賴型 if**，在 then 分支中可以使用條件的證明 `h`）。實際上 else 分支永遠不會發生，下一段就證明這件事。

**第三段：證明 `pts n` 的點都在 `K` 中。**

```lean
  have hK' : ∀ n, ∀ c, c ∈ pts n → c ∈ K := by
    intro n; induction n with
    | zero => intro c hc; exact absurd (show c ∈ ([] : List X) from hc) (by intro h; cases h)
    | succ n ih =>
      intro c hc
      have : pts (n + 1) = Classical.choose (step (pts n) ih) :: pts n := by
        show (if h : (∀ c, c ∈ pts n → c ∈ K) then _ else _) = _; rw [dite_eq_left ih]
      rw [this] at hc
      rcases List.mem_cons.mp hc with e | e
      · rw [e]; exact (Classical.choose_spec (step (pts n) ih)).1
      · exact ih c e
```

對 `n` 做歸納：
- `n = 0`：空串列沒有成員，`cases h` 直接排除。
- `n + 1`：由歸納假設 `ih`（`pts n ⊆ K`），依賴型 if 走 then 分支（`dite_eq_left ih` 把 `if` 化簡成 then 分支），所以 `pts (n+1) = 新點 :: pts n`。新點在 `K` 中由 `Classical.choose_spec`（取出的點確實滿足性質）的第一部分給出；舊點由 `ih` 給出。

**第四段：定義序列 `u` 並證明兩兩距離 `≥ ε`。**

```lean
  let u : Nat → X := fun n => Classical.choose (step (pts n) (hK' n))
  have hu : ∀ n, u n ∈ K ∧ ∀ c, c ∈ pts n → ε ≤ d (u n) c := fun n => Classical.choose_spec (step (pts n) (hK' n))
  have hpts : ∀ n m, m < n → u m ∈ pts n := by
    -- …（省略：對 n 歸納，pts (n+1) = u n :: pts n）
  have sep : ∀ m n, m < n → ε ≤ d (u n) (u m) := fun m n h => (hu n).2 _ (hpts n m h)
```

- `u n` 就是第 `n` 步新選的點；`hu` 記錄它在 `K` 中且離 `pts n` 的每個點都 `≥ ε`。
- `hpts`：所有更早的點 `u m`（`m < n`）都在 `pts n` 中——同樣用歸納，配合 `pts (n+1) = u n :: pts n`。
- `sep`：合起來，`m < n` 時 `d(u n, u m) ≥ ε`。

**第五段：用序列緊緻導出矛盾。**

```lean
  obtain ⟨φ, hφ, L, _, hL⟩ := hK u (fun n => (hu n).1)
  obtain ⟨N, hN⟩ := hL (ε * inv (1 + 1)) (mul_pos hε (inv_pos (by grind)))
  have a := hN N (Nat.le_refl N); have b := hN (N + 1) (by omega)
  have t := d_tri (u (φ (N + 1))) L (u (φ N))
  rw [d_comm L] at t
  have := sep (φ N) (φ (N + 1)) (hφ N)
  have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
    -- …（省略：ε/2 + ε/2 = ε 的代數計算）
  grind
```

- `hK u …`：`u` 有子序列 `u ∘ φ` 收斂到 `L`。
- 取 `ε/2`（本庫寫成 `ε * inv (1 + 1)`，`inv` 是倒數），得到 `N`。
- `a`、`b`：`d(u(φ N), L) < ε/2`、`d(u(φ(N+1)), L) < ε/2`。
- `t`：三角不等式 `d(u(φ(N+1)), u(φ N)) ≤ d(u(φ(N+1)), L) + d(L, u(φ N))`，再用對稱性把 `d(L, ·)` 翻成 `d(·, L)`。
- `sep`：因 `φ N < φ (N+1)`，`d(u(φ(N+1)), u(φ N)) ≥ ε`。
- 最後 `grind` 把這些不等式和 `ε/2 + ε/2 = ε` 組合起來：`ε ≤ … < ε/2 + ε/2 = ε`，矛盾。

---

### 定理：`Minilib.TopSp.MetricSp.seqCompact_complete`

- **Lean 敘述**：

```lean
theorem seqCompact_complete {K : Set X} (hK : SeqCompact K) {u : Nat → X} (hu : ∀ n, u n ∈ K) (hc : CauchyM u) :
    ∃ L, L ∈ K ∧ Conv u L := by
```

- **白話翻譯**：`K` 序列緊緻，`u` 是 `K` 中的 Cauchy 序列，那麼 `u` 收斂到 `K` 中某個點 `L`。
- **證明思路**：見「紙筆證明二」：Cauchy 序列只要有一個收斂子序列，本身就收斂到同一個極限。
- **Lean 證明逐段解說**：

```lean
  obtain ⟨φ, hφ, L, hLK, hL⟩ := hK u hu
  refine ⟨L, hLK, fun ε hε => ?_⟩
  have h2 : 0 < ε * inv (1 + 1) := mul_pos hε (inv_pos (by grind))
  obtain ⟨N1, hN1⟩ := hc _ h2
  obtain ⟨N2, hN2⟩ := hL _ h2
```

取收斂子序列與極限 `L`，宣告 `L` 就是答案，接著證 `Conv u L`：給定 `ε`，用 `ε/2` 從 Cauchy 性質取 `N1`、從子序列收斂取 `N2`。

```lean
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have hφn := phi_ge hφ (N1 + N2)
  have a := hN1 n (φ (N1 + N2)) (by omega) (by omega)
  have b := hN2 (N1 + N2) (by omega)
  have t := d_tri (u n) (u (φ (N1 + N2))) L
```

用 `N = N1 + N2`。`phi_ge` 說嚴格遞增的 `φ` 滿足 `φ k ≥ k`，所以 `φ(N1+N2) ≥ N1`，可以套 Cauchy 條件（`a`），`omega` 負責這些自然數不等式。`b` 是子序列在 `N1+N2` 處離 `L` 小於 `ε/2`，`t` 是三角不等式。

```lean
  have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
    have := mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
    rw [show ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) by grind, this, mul_one]
  grind
```

證 `ε/2 + ε/2 = ε`：先提出 `ε * ((1+1) * inv(1+1))`，再用 `mul_inv_cancel`（`a ≠ 0` 時 `a * a⁻¹ = 1`）。為了說明 `1 + 1 ≠ 0`，用了本庫嚴格序的定義：`a < b` 定義為 `a ≤ b ∧ a ≠ b`（第 4 章），所以 `0 < 1 + 1` 的第二部分 `.2` 就是 `0 ≠ 1 + 1`，再用 `.symm` 翻轉。最後 `grind` 組合 `a`、`b`、`t` 得到 `d(u n, L) < ε`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `MetricSp` (class) | 度量空間：`d x x = 0`、對稱、三角不等式（未要求 `d x y = 0 ⇒ x = y`） | 定義 |
| `d_nonneg` | 距離非負：`0 ≤ d x y` | 三角不等式 `d x x ≤ d x y + d y x` 加對稱性，`grind` |
| `Conv` / `CauchyM` (def) | 序列收斂／Cauchy | 定義 |
| `SeqCompact` (def) | 每個序列都有收斂到 `K` 中的子序列 | 定義 |
| `TotBdd` (def) | 每個 `ε` 都有有限 `ε`-網（球心在 `K` 中） | 定義 |
| `phi_ge` | 若 `φ n < φ (n+1)` 對所有 `n`，則 `n ≤ φ n` | 對 `n` 的結構遞迴，`omega` |

## 本章值得注意的 Lean 寫法

- **`class … where` 型別類別**：`MetricSp X` 把距離和公理包成一個「`X` 擁有的結構」；後面寫 `[MetricSp X]` 就能直接用 `d`、`d_tri` 等名稱。
- **`attribute [local instance] Classical.propDecidable`**：讓本檔中**任何命題**都能被 `if … then … else` 判斷（古典邏輯），這樣 `pts` 的定義裡才能寫 `if h : (∀ c, c ∈ L → c ∈ K) then …`。
- **`Classical.byContradiction`**：反證法，`fun hno => …` 拿到「結論的否定」後要推出 `False`。
- **`Classical.choose` / `Classical.choose_spec`**：從「存在某個 `x` 滿足 `P`」的證明中，取出一個具體的 `x`（`choose`），以及「它確實滿足 `P`」的證明（`choose_spec`）。這是選擇公理在 Lean 中的形式，用來把「每一步都存在新點」變成一個真正的序列。
- **`Nat.rec`**：自然數上的原始遞迴子，`Nat.rec 初值 (fun n 上一步的值 => 下一步的值) n`。
- **依賴型 if `if h : P then … else …` 與 `dite_eq_left`**：then 分支可以使用 `h : P`；`dite_eq_left` 在已知 `P` 成立時把整個 if 化簡成 then 分支。
- **樣式比對定義 `phi_ge`**：用 `| 0 => …`、`| n + 1 => …` 分情況定義證明，等於數學歸納法。
- **`ε * inv (1 + 1)`**：本庫沒有 `/2` 的專用寫法，用「乘上 `2` 的倒數」表示 `ε/2`。

## 小結

本章引入度量空間 `MetricSp`，並證明序列緊緻的集合既完全有界、又完備；其中「貪婪選點」的構造示範了如何用 `Nat.rec` 加 `Classical.choose` 在 Lean 中做「每一步依賴之前所有選擇」的遞迴構造。下一章第 86 章（`UrysohnMetric`）`import Minilib.MetricCompact`，在同一個 `MetricSp` 設定下證明度量空間的 Urysohn 引理。
