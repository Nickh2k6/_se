# 第 83 章　Connected：連通性與閉區間的連通

> 原始檔：`Minilib/Connected.lean`（約 67 行）　依賴：`CompactInterval`（第 82 章；間接用到第 81 章 `GenTopology` 與第 14 章 `RealAnalysis` 的 `interval_induction`）　新增公理：無

## 本章重點

這一章定義**連通**（connected）：一個集合不能被兩個開集「切成兩塊」。主要結果有兩個：

1. `connected_image`：**連通集的連續像還是連通的**。
2. `connected_Icc`：**實數上的閉區間 `[a, b]` 是連通的**。

第二個結果的證明和上一章的 `compact_Icc` 幾乎一模一樣，都靠「區間歸納原理」`interval_induction`（第 14 章），也就是實數的完備性。把這兩個結果合起來，就得到「連續函數把區間映成連通集」，這正是**中間值定理**背後的拓樸版本。

## 數學背景

### 什麼是「連通」？

直覺上，一個集合「連通」是指它「只有一整塊」，不能拆成兩個彼此分開的部分。形式上：

> 集合 `K` **不連通**，是指存在兩個開集 `U`、`V`，滿足
> 1. `K ⊆ U ∪ V`（兩個開集一起蓋住 `K`）；
> 2. `K ∩ U ∩ V = ∅`（在 `K` 裡它們不重疊）；
> 3. `K ∩ U ≠ ∅` 且 `K ∩ V ≠ ∅`（兩塊都非空）。
>
> `K` **連通** ⟺ 這種 `U, V` 不存在。

例子：`[0, 1] ∪ [2, 3]` 不連通——取 `U = (−1, 1.5)`、`V = (1.5, 4)` 就把它切開了。而本章要證明，單一個閉區間 `[a, b]` 怎麼切都切不開。

### 連續像保持連通（紙筆證明）

設 `f` 連續、`K` 連通。若 `f(K)` 被開集 `U, V` 切成兩塊，那麼原像 `f⁻¹(U)`、`f⁻¹(V)` 也是開集（因為 `f` 連續），而且會用同樣的方式把 `K` 切成兩塊——和 `K` 連通矛盾。

### 閉區間連通（紙筆證明）

設 `[a, b]` 被開集 `U, V` 切開。不失一般性設 `a ∈ U`（否則把 `U, V` 對調）。我們證明「`[a, b]` 整個都在 `U` 裡」，這樣 `V` 那一塊就是空的，矛盾。

令 `P(x)`：「`[a, x] ⊆ U`」。用區間歸納：

- **起點**：`P(a)`，因為 `a ∈ U`。
- **往右推**：看任一點 `s ∈ [a, b]`，它在 `U` 或 `V` 中：
  - 若 `s ∈ U`：`U` 是開集，有 `δ`-球在 `U` 中。若 `[a, x] ⊆ U`（`x` 在 `s` 左邊、距離 `< δ`），那 `[a, t]`（`t` 在 `s` 右邊、距離 `< δ`）中多出來的點都在 `δ`-球裡，故也在 `U` 中。
  - 若 `s ∈ V`：`V` 是開集，有 `δ`-球在 `V` 中。這時如果有某個靠近 `s` 的 `x` 滿足 `[a, x] ⊆ U`，那 `x` 同時在 `U` 和 `V` 中，與「不重疊」矛盾。所以這個情況下「往右推」的前提根本不會發生，結論自動成立（「空虛地真」）。
- 推到 `b` 就得到 `[a, b] ⊆ U`。

## 定義與符號

### `IsConnected`

```lean
/-- **連通**。 -/
def IsConnected {α : Type} (T : TopSpace α) (K : Set α) : Prop :=
  ∀ U V, T.IsOpen U → T.IsOpen V → (∀ x, x ∈ K → x ∈ U ∨ x ∈ V) → (∀ x, x ∈ K → x ∈ U → x ∈ V → False) →
    (∃ x, x ∈ K ∧ x ∈ U) → (∃ x, x ∈ K ∧ x ∈ V) → False
```

把它讀成一句長長的「若……則矛盾」：

- `T : TopSpace α`：所在的拓樸空間（第 81 章）；`K`：要討論的集合。
- `∀ U V, T.IsOpen U → T.IsOpen V →`：對任意兩個開集 `U, V`，
- `(∀ x, x ∈ K → x ∈ U ∨ x ∈ V) →`：如果它們蓋住 `K`，
- `(∀ x, x ∈ K → x ∈ U → x ∈ V → False) →`：而且在 `K` 中不重疊，
- `(∃ x, x ∈ K ∧ x ∈ U) → (∃ x, x ∈ K ∧ x ∈ V) →`：而且兩塊都非空，
- `False`：那就矛盾。

也就是「不存在把 `K` 切成兩塊的開集對」。用「推出 `False`」來表達「不存在」，是 Lean 中常見的寫法，好處是使用時直接把各個條件餵進去就能得到矛盾。

## 招牌定理精講

### 定理：`Minilib.TopSp.connected_image`

- **Lean 敘述**：

```lean
theorem connected_image {α β : Type} {T : TopSpace α} {T' : TopSpace β} {f : α → β} (hf : Continuous T T' f)
    {K : Set α} (hK : IsConnected T K) : IsConnected T' (image f K) :=
```

- **白話翻譯**：
  - `T`、`T'`：`α` 和 `β` 上的拓樸；`f : α → β`；`hf`：`f` 連續（開集的原像是開集）。
  - `hK`：`K` 在 `T` 中連通。
  - 結論：像集 `image f K = f(K) = { f(a) | a ∈ K }` 在 `T'` 中連通。
- **證明思路**：假設開集 `U, V` 把 `f(K)` 切開，則 `f⁻¹(U), f⁻¹(V)` 把 `K` 切開，套用 `hK` 得到矛盾。
- **Lean 證明逐段解說**：

```lean
  fun U V hU hV hcov hdis ⟨_, ⟨x, hx, rfl⟩, hxU⟩ ⟨_, ⟨y, hy, rfl⟩, hyV⟩ =>
    hK (preimage f U) (preimage f V) (hf U hU) (hf V hV) (fun z hz => hcov (f z) ⟨z, hz, rfl⟩)
      (fun z hz h1 h2 => hdis (f z) ⟨z, hz, rfl⟩ h1 h2) ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
```

這是一個不用 `by` 的「項證明」（直接寫出證明物件）。

- 第一行接收 `IsConnected T' (image f K)` 定義中的所有參數：開集 `U, V`、它們是開集的證明 `hU, hV`、覆蓋 `hcov`、不重疊 `hdis`，以及兩個非空見證。非空見證「`f(K)` 中有點在 `U` 裡」原本是 `⟨b, hb, hbU⟩`，其中 `hb : b ∈ image f K` 又是 `⟨x, hx, (f x = b)⟩`。樣式 `⟨_, ⟨x, hx, rfl⟩, hxU⟩` 一次把這兩層拆開，`rfl` 直接把 `b` 代換成 `f x`。
- 第二、三行把 `hK`（`K` 連通）套在原像 `f⁻¹(U)`、`f⁻¹(V)` 上，依序提供：
  - 原像是開集：`hf U hU`、`hf V hV`；
  - 原像蓋住 `K`：對 `z ∈ K`，`f z ∈ f(K)`，由 `hcov` 知 `f z ∈ U ∨ f z ∈ V`，而 `z ∈ preimage f U` 按定義就是 `f z ∈ U`；
  - 原像在 `K` 中不重疊：同理由 `hdis` 得到；
  - 兩塊非空：`x ∈ K` 且 `f x ∈ U`；`y ∈ K` 且 `f y ∈ V`。
- `hK` 回傳 `False`，證明完成。

---

### 定理：`Minilib.TopSp.connected_Icc`

這個定理的主要工作在輔助引理 `interval_in_U` 裡，所以一起講。

#### 輔助引理 `interval_in_U`

- **Lean 敘述**：

```lean
/-- `a ∈ U` 時的情形。 -/
theorem interval_in_U {a b : Real} (hab : a ≤ b) {U V : Set Real}
    (hU : (metricTop Real Real).IsOpen U) (hV : (metricTop Real Real).IsOpen V)
    (hcov : ∀ x, a ≤ x → x ≤ b → x ∈ U ∨ x ∈ V) (hdis : ∀ x, a ≤ x → x ≤ b → x ∈ U → x ∈ V → False)
    (haU : a ∈ U) : ∀ y, a ≤ y → y ≤ b → y ∈ U := by
```

- **白話翻譯**：`U, V` 是實數線上的開集，一起蓋住 `[a, b]`（`hcov`），在 `[a, b]` 中不重疊（`hdis`），且左端點 `a ∈ U`（`haU`）。結論：`[a, b]` 整個在 `U` 裡。
- **Lean 證明**：

```lean
  have key := interval_induction hab (fun x => ∀ y, a ≤ y → y ≤ x → y ∈ U)
    (fun y h1 h2 => by rw [le_antisymm _ _ h2 h1]; exact haU)
```

性質 `P(x)` 是「`[a, x] ⊆ U`」。起點：若 `a ≤ y ≤ a`，則 `y = a`（`le_antisymm`），用 `rw` 換掉後就是 `haU`。

```lean
    (fun s h1 h2 => by
      rcases hcov s h1 h2 with hs | hs
      · obtain ⟨δ, hδ, hb⟩ := hU s hs
        refine ⟨δ, hδ, fun x hx1 hx2 hxa hPx t ht1 ht2 ht3 y hy1 hy2 => ?_⟩
        by_cases hyx : y ≤ x
        · exact hPx y hy1 hyx
        · exact hb y (by rw [dist_eq_abs]; grind [LinearOrderedField.abs])
```

往右推的步驟，先用 `rcases` 分成 `s ∈ U` 與 `s ∈ V` 兩種情況。這是 `s ∈ U` 的情況：從 `U` 開取得 `δ`；要證 `[a, t] ⊆ U`，對其中的 `y` 再分 `y ≤ x`（用已知的 `P(x)`，即 `hPx`）或 `y > x`（此時 `s − δ < x < y ≤ t < s + δ`，故 `|y − s| < δ`，落在 `δ`-球中）。不等式交給 `grind`。

```lean
      · obtain ⟨δ, hδ, hb⟩ := hV s hs
        refine ⟨δ, hδ, fun x hx1 hx2 hxa hPx t _ _ _ => absurd (hdis x hxa (by grind) (hPx x hxa (le_refl x))
          (hb x (by rw [dist_eq_abs]; grind [LinearOrderedField.abs]))) id⟩)
```

`s ∈ V` 的情況：從 `V` 開取得 `δ`。假設有 `x ∈ (s − δ, s]`、`x ≥ a` 且 `P(x)` 成立，我們直接導出矛盾：

- `x ≤ b`（因為 `x ≤ s ≤ b`，`by grind`）；
- `x ∈ U`：`P(x)` 套在 `y = x` 上（`hPx x hxa (le_refl x)`）；
- `x ∈ V`：`|x − s| < δ`，落在 `V` 的 `δ`-球中；
- 於是 `hdis` 給出 `False`。

`absurd h id` 的意思是：由 `False` 可以推出任何目標（這裡目標是「對所有 `t` 都 `P(t)`」）。

```lean
  intro y h1 h2
  exact key y h1 h2
```

`key` 就是 `P(b)`，即 `[a, b] ⊆ U`，拿來直接回答。

#### 主定理 `connected_Icc`

- **Lean 敘述**：

```lean
theorem connected_Icc {a b : Real} (hab : a ≤ b) :
    IsConnected (metricTop Real Real) (fun x => a ≤ x ∧ x ≤ b) := by
```

- **白話翻譯**：在實數的一般（度量）拓樸下，當 `a ≤ b` 時，閉區間 `[a, b]` 是連通的。
- **證明思路**：設 `U, V` 切開 `[a, b]`，`x ∈ U`、`y ∈ V` 是兩塊的見證。看 `a` 在哪一塊：若 `a ∈ U`，由 `interval_in_U` 得 `y ∈ U`，與 `y ∈ V` 加上不重疊矛盾；若 `a ∈ V`，把 `U, V` 的角色對調再用一次 `interval_in_U`。
- **Lean 證明逐段解說**：

```lean
  intro U V hU hV hcov hdis ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  have hcov' : ∀ z, a ≤ z → z ≤ b → z ∈ U ∨ z ∈ V := fun z h1 h2 => hcov z ⟨h1, h2⟩
  have hdis' : ∀ z, a ≤ z → z ≤ b → z ∈ U → z ∈ V → False := fun z h1 h2 => hdis z ⟨h1, h2⟩
```

先展開連通的定義拿到所有假設。`hcov'`、`hdis'` 只是把「`z ∈ [a,b]`」這個「且」拆成兩個分開的前提 `a ≤ z`、`z ≤ b`，讓它的形狀符合 `interval_in_U` 的要求。

```lean
  rcases hcov' a (le_refl a) hab with haU | haV
  · exact hdis' y hy.1 hy.2 (interval_in_U hab hU hV hcov' hdis' haU y hy.1 hy.2) hyV
  · exact hdis' x hx.1 hx.2 hxU (interval_in_U hab hV hU (fun z h1 h2 => (hcov' z h1 h2).symm)
      (fun z h1 h2 h3 h4 => hdis' z h1 h2 h4 h3) haV x hx.1 hx.2)
```

- `a ∈ U`：`interval_in_U` 給出 `y ∈ U`，加上 `y ∈ V`，`hdis'` 導出矛盾。
- `a ∈ V`：把 `V` 當成新的 `U`、`U` 當成新的 `V` 呼叫 `interval_in_U`。這時覆蓋條件要從「`∈ U ∨ ∈ V`」換成「`∈ V ∨ ∈ U`」，用 `.symm`（「或」的交換律）；不重疊條件則把兩個成員證明的順序對調（`h4 h3`）。得到 `x ∈ V`，與 `x ∈ U` 矛盾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `IsConnected` (def) | `K` 不能被兩個開集切成不交、非空的兩塊 | 以「所有切法都推出 `False`」表達 |
| `connected_image` | 連通集的連續像連通 | 把切開像集的 `U, V` 拉回成原像，套用原集合的連通性 |
| `interval_in_U` | 若開集 `U, V` 切 `[a, b]` 且 `a ∈ U`，則 `[a, b] ⊆ U` | `interval_induction`；`s ∈ V` 的情形空虛成立 |
| `connected_Icc` | `[a, b]` 連通 | 依 `a ∈ U` 或 `a ∈ V` 分情況套用 `interval_in_U` |

## 本章值得注意的 Lean 寫法

- **巢狀匿名建構子樣式 `⟨_, ⟨x, hx, rfl⟩, hxU⟩`**：在 `fun` 的參數位置一口氣拆開兩層「存在」；其中的 `rfl` 樣式表示「這裡的等式 `f x = b` 直接拿來把 `b` 換成 `f x`」。
- **項證明（term-mode proof）**：`connected_image` 完全沒有 `by`，整個證明就是一個 `fun … => hK …` 的式子。對「把假設重新組裝」型的證明，這樣寫很精簡。
- **`absurd h id`**：`absurd : a → ¬a → b`。這裡 `h : False`，而 `id : False → False` 可視為 `¬False`，於是可以推出任何目標。
- **`rcases … with hs | hs`**：把「或」拆成兩個分支；兩個分支可以使用相同的名稱 `hs`，因為它們互不干擾。
- **`(hcov' z h1 h2).symm`**：`Or.symm` 把 `p ∨ q` 變成 `q ∨ p`。
- **`grind [LinearOrderedField.abs]`**：展開絕對值後解線性不等式（第 82 章也用過）。

## 小結

本章定義了連通性，證明連通性在連續映射下保持，並用區間歸納證明 `[a, b]` 連通——兩者合起來就是中間值定理的拓樸核心。下一章第 84 章（`ProdTop`）`import Minilib.Connected`，在其中介紹乘積拓樸、商拓樸，並證明「道路連通 ⇒ 連通」，會直接用到本章的 `connected_Icc` 與 `connected_image` 的想法。
