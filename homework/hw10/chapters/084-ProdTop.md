# 第 84 章　ProdTop：乘積拓樸、商拓樸、道路連通

> 原始檔：`Minilib/ProdTop.lean`（約 95 行）　依賴：`Connected`（第 83 章；間接用到第 81、82 章）　新增公理：無

## 本章重點

這一章介紹兩種「從舊拓樸空間造新拓樸空間」的標準方法，再加上一個連通性的應用：

1. **乘積拓樸** `prodTop`：讓 `α × β`（序對的集合）成為拓樸空間；證明兩個投影連續（`continuous_fst`、`continuous_snd`），以及 **`continuous_pair`**：兩個分量都連續的映射 `z ↦ (f z, g z)` 是連續的。
2. **商拓樸** `quotTop`：給一個滿射般的映射 `q : α → β`，在 `β` 上定義「原像開就算開」的拓樸；證明 **`quot_universal`**：`g` 從商空間出發連續 ⟺ `g ∘ q` 連續。
3. **道路連通** `PathConnected`，以及招牌定理 **`path_connected_connected`**：道路連通 ⇒ 連通。它是把第 83 章的「`[0, 1]` 連通」和「連續像保持連通」直接組合起來的結果。

## 數學背景

### 乘積拓樸

平面 `ℝ²` 上的開集可以這樣描述：每個點都被某個「開矩形」包住，而矩形整個在集合裡。推廣到一般空間 `α × β`：

> `U ⊆ α × β` 是開集 ⟺ 對 `U` 中每一點 `p = (p₁, p₂)`，都能找到 `α` 的開集 `A ∋ p₁`、`β` 的開集 `B ∋ p₂`，使得「開盒」`A × B ⊆ U`。

這個拓樸的重要性質（**泛性質**，universal property）：映射 `z ↦ (f z, g z)` 連續，恰好在 `f` 和 `g` 都連續的時候。本庫證明了其中「分量連續 ⇒ 合起來連續」這個方向（另一方向可以由投影連續加上合成連續得到，但本檔沒有另外寫成定理）。

紙筆證明：設 `U` 是乘積中的開集。`(f, g)⁻¹(U)` 可以寫成所有 `f⁻¹(A) ∩ g⁻¹(B)` 的聯集，其中 `A × B` 跑遍 `U` 裡的開盒。每個 `f⁻¹(A) ∩ g⁻¹(B)` 都是開集的交（因 `f, g` 連續），所以整個聯集是開集。

### 商拓樸

如果有映射 `q : α → β`（典型例子：把 `[0, 1]` 的兩端點黏在一起變成圓），我們想在 `β` 上放一個「讓 `q` 連續的最大拓樸」：

> `V ⊆ β` 是開集 ⟺ `q⁻¹(V)` 在 `α` 中是開集。

它的泛性質：從 `β` 出發的映射 `g` 是連續的 ⟺ `g ∘ q` 是連續的。原因是 `(g ∘ q)⁻¹(W) = q⁻¹(g⁻¹(W))`，而「`g⁻¹(W)` 在商拓樸中開」按定義就是「`q⁻¹(g⁻¹(W))` 在 `α` 中開」，兩邊根本是同一句話。

### 道路連通 ⇒ 連通

**道路**（path）是一條連續映射 `p : [0, 1] → K`。集合 `K` **道路連通**，是說任兩點 `x, y ∈ K` 都能用一條在 `K` 中的道路連起來，`p(0) = x`、`p(1) = y`。

紙筆證明「道路連通 ⇒ 連通」：設開集 `U, V` 把 `K` 切成兩塊，`x ∈ U`、`y ∈ V`。取連接 `x, y` 的道路 `p`。`[0, 1]` 連通（第 83 章），所以它的連續像 `p([0, 1])` 連通。但 `U, V` 也會把 `p([0, 1])` 切成兩塊（`p(0) = x ∈ U`、`p(1) = y ∈ V`），矛盾。

## 定義與符號

### `prodTop`：乘積拓樸

```lean
/-- **乘積拓樸**。 -/
def prodTop (T : TopSpace α) (T' : TopSpace β) : TopSpace (α × β) where
  IsOpen U := ∀ p, p ∈ U → ∃ A B, T.IsOpen A ∧ T'.IsOpen B ∧ p.1 ∈ A ∧ p.2 ∈ B ∧ ∀ q : α × β, q.1 ∈ A → q.2 ∈ B → q ∈ U
  open_univ := fun p _ => ⟨univ, univ, T.open_univ, T'.open_univ, trivial, trivial, fun _ _ _ => trivial⟩
  open_inter s t hs ht := fun p ⟨h1, h2⟩ => by
    obtain ⟨A, B, hA, hB, a1, b1, hsub⟩ := hs p h1
    obtain ⟨A', B', hA', hB', a2, b2, hsub'⟩ := ht p h2
    exact ⟨A ∩ A', B ∩ B', T.open_inter _ _ hA hA', T'.open_inter _ _ hB hB', ⟨a1, a2⟩, ⟨b1, b2⟩,
      fun q hq1 hq2 => ⟨hsub q hq1.1 hq2.1, hsub' q hq1.2 hq2.2⟩⟩
  open_sUnion S hS := fun p ⟨s, hs, hp⟩ => by
    obtain ⟨A, B, hA, hB, a, b, hsub⟩ := hS s hs p hp
    exact ⟨A, B, hA, hB, a, b, fun q h1 h2 => ⟨s, hs, hsub q h1 h2⟩⟩
```

- `α × β` 是 Lean 的**積型別**（序對型別），元素 `p` 的兩個分量用 `p.1`、`p.2` 取出。
- `IsOpen U`：對 `U` 中每點 `p`，存在開集 `A`（在 `T` 中）、`B`（在 `T'` 中），`p.1 ∈ A`、`p.2 ∈ B`，而且所有 `q.1 ∈ A`、`q.2 ∈ B` 的 `q` 都在 `U` 中——也就是開盒 `A × B ⊆ U`。
- `open_univ`：全集取開盒 `univ × univ`。
- `open_inter`：`p ∈ s ∩ t`，分別在 `s`、`t` 裡找到開盒 `A × B`、`A' × B'`，那 `(A ∩ A') × (B ∩ B')` 是兩者的交，仍是開盒且在 `s ∩ t` 裡。
- `open_sUnion`：`p` 在某個 `s ∈ S` 中，`s` 裡的開盒自然也在聯集裡。

### `quotTop`：商拓樸

```lean
/-- **商拓樸**。 -/
def quotTop (T : TopSpace α) (q : α → β) : TopSpace β where
  IsOpen V := T.IsOpen (preimage q V)
  open_univ := T.open_univ
  open_inter s t hs ht := T.open_inter _ _ hs ht
  open_sUnion S hS := by
    have e : preimage q (sUnion S) = sUnion (fun W => ∃ V, V ∈ S ∧ W = preimage q V) := by
      apply Set.ext; intro x; constructor
      · rintro ⟨V, hV, hx⟩; exact ⟨preimage q V, ⟨V, hV, rfl⟩, hx⟩
      · rintro ⟨W, ⟨V, hV, rfl⟩, hx⟩; exact ⟨V, hV, hx⟩
    show T.IsOpen (preimage q (sUnion S))
    rw [e]; exact T.open_sUnion _ fun W ⟨V, hV, hW⟩ => by rw [hW]; exact hS V hV
```

- `IsOpen V`：`q` 下的原像在 `T` 中開。
- `open_univ` 與 `open_inter` 可以直接沿用 `T` 的對應性質，因為 `q⁻¹(univ) = univ`、`q⁻¹(s ∩ t) = q⁻¹(s) ∩ q⁻¹(t)` 在本庫的集合定義下**按定義就相等**，Lean 不需要額外證明。
- `open_sUnion`：需要先證明集合等式 `e`：「聯集的原像 = 原像的聯集」，再用 `T` 的任意聯集封閉。

注意 `quotTop` 並沒有要求 `q` 是滿射；定義對任何 `q` 都成立。

### `PathConnected`：道路連通

```lean
/-- **道路連通**：任兩點都有連續路徑 `[0, 1] → K` 連接。 -/
def PathConnected (T : TopSpace α) (K : Set α) : Prop :=
  ∀ x y, x ∈ K → y ∈ K → ∃ p : Real → α, Continuous (metricTop Real Real) T p ∧ p 0 = x ∧ p 1 = y ∧
    ∀ t, 0 ≤ t → t ≤ 1 → p t ∈ K
```

- 對 `K` 中任兩點 `x, y`，存在一個函式 `p : Real → α`：
  - 從實數（度量拓樸）到 `T` 是連續的；
  - `p 0 = x`、`p 1 = y`；
  - 對 `0 ≤ t ≤ 1`，`p t ∈ K`（道路不離開 `K`）。
- 小細節：這裡的道路定義在**整條實數線**上，並且要求在整條線上連續，而不是只在 `[0, 1]` 上（本庫沒有使用第 82 章的子空間拓樸來表示 `[0, 1]`）。這比一般教科書的定義稍微強一點，但證明「道路連通 ⇒ 連通」時更方便，因為可以直接套第 83 章的 `connected_image` 與 `connected_Icc`。

## 招牌定理精講

### 定理：`Minilib.TopSp.continuous_pair`

- **Lean 敘述**：

```lean
theorem continuous_pair {T : TopSpace α} {T' : TopSpace β} {T'' : TopSpace γ} {f : γ → α} {g : γ → β}
    (hf : Continuous T'' T f) (hg : Continuous T'' T' g) : Continuous T'' (prodTop T T') (fun z => (f z, g z)) := by
```

- **白話翻譯**：`f : γ → α`、`g : γ → β` 都是連續映射（`hf`、`hg`），那麼把它們「並排」的映射 `z ↦ (f z, g z)` 從 `γ` 到乘積空間 `α × β`（乘積拓樸）也是連續的。
- **證明思路**：見上面「數學背景」：原像寫成一堆 `f⁻¹(A) ∩ g⁻¹(B)` 的聯集。
- **Lean 證明逐段解說**：

```lean
  intro U hU
  -- `(f, g)⁻¹(U) = ⋃ { f⁻¹(A) ∩ g⁻¹(B) : A × B ⊆ U }`
  have e : preimage (fun z => (f z, g z)) U = sUnion (fun W => ∃ A B, T.IsOpen A ∧ T'.IsOpen B ∧
      (∀ q : α × β, q.1 ∈ A → q.2 ∈ B → q ∈ U) ∧ W = preimage f A ∩ preimage g B) := by
```

取乘積空間中的開集 `U`，要證它的原像在 `T''` 中開。先證集合等式 `e`：原像等於「所有形如 `f⁻¹(A) ∩ g⁻¹(B)`、且 `A × B ⊆ U` 的集合」的聯集。

```lean
    apply Set.ext; intro z; constructor
    · intro hz
      obtain ⟨A, B, hA, hB, a, b, hsub⟩ := hU (f z, g z) hz
      exact ⟨preimage f A ∩ preimage g B, ⟨A, B, hA, hB, hsub, rfl⟩, ⟨a, b⟩⟩
    · rintro ⟨W, ⟨A, B, _, _, hsub, rfl⟩, ⟨h1, h2⟩⟩
      exact hsub (f z, g z) h1 h2
```

`Set.ext` 把集合相等化為「對每個 `z`，兩邊的成員關係等價」，`constructor` 拆成兩個方向：

- `⊆`：若 `(f z, g z) ∈ U`，由 `U` 開找到開盒 `A × B ⊆ U` 包住它，那 `z ∈ f⁻¹(A) ∩ g⁻¹(B)`，而這個集合是聯集中的一員。
- `⊇`：若 `z` 在某個 `f⁻¹(A) ∩ g⁻¹(B)` 中，則 `(f z, g z) ∈ A × B ⊆ U`。

```lean
  rw [e]
  exact T''.open_sUnion _ fun W ⟨A, B, hA, hB, _, hW⟩ => by rw [hW]; exact T''.open_inter _ _ (hf A hA) (hg B hB)
```

把目標改寫成聯集，套用「任意聯集是開集」；每個成員 `W = f⁻¹(A) ∩ g⁻¹(B)` 是兩個開集的交（`hf A hA`、`hg B hB` 給出兩個原像開），所以開。

---

### 定理：`Minilib.TopSp.quot_universal`

- **Lean 敘述**：

```lean
theorem quot_universal (T : TopSpace α) (q : α → β) {T'' : TopSpace γ} (g : β → γ) :
    Continuous (quotTop T q) T'' g ↔ Continuous T T'' (fun x => g (q x)) :=
```

- **白話翻譯**：在 `β` 上放商拓樸 `quotTop T q`。對任意 `g : β → γ`，`g` 連續 ⟺ 合成 `g ∘ q : α → γ` 連續。
- **證明思路**：兩邊展開後都是「對每個開集 `U`，`q⁻¹(g⁻¹(U))` 在 `T` 中開」。
- **Lean 證明**：

```lean
  ⟨fun h U hU => h U hU, fun h U hU => h U hU⟩
```

兩個方向的證明一模一樣：拿到一邊的證明 `h`，直接用在 `U` 上就是另一邊要的東西。Lean 能接受，是因為 `preimage (fun x => g (q x)) U` 與 `preimage q (preimage g U)` 按定義展開後完全相同（**定義相等**，definitional equality）。

---

### 定理：`Minilib.TopSp.path_connected_connected`

- **Lean 敘述**：

```lean
theorem path_connected_connected {T : TopSpace α} {K : Set α} (hK : PathConnected T K) : IsConnected T K := by
```

- **白話翻譯**：在任意拓樸空間 `T` 中，道路連通的集合 `K` 一定連通。
- **證明思路**：見「數學背景」——用道路的像 `p([0, 1])` 作為中介，它連通，卻被 `U, V` 切開，矛盾。
- **Lean 證明逐段解說**：

```lean
  intro U V hU hV hcov hdis ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  obtain ⟨p, hp, h0, h1, hpK⟩ := hK x y hx hy
  have hI := connected_image hp (connected_Icc (show (0 : Real) ≤ 1 from le_of_lt zero_lt_one))
```

展開 `IsConnected`：拿到切開 `K` 的開集 `U, V`、`x ∈ K ∩ U`、`y ∈ K ∩ V`。由道路連通取得道路 `p`。然後：

- `connected_Icc`（第 83 章）：`[0, 1]` 連通，前提 `0 ≤ 1` 用 `le_of_lt zero_lt_one`（由 `0 < 1` 得到）。
- `connected_image hp …`：`[0, 1]` 在連續的 `p` 下的像 `p([0, 1])` 連通，記為 `hI`。

```lean
  refine hI U V hU hV (fun z ⟨t, ht, hz⟩ => hz ▸ hcov _ (hpK t ht.1 ht.2))
    (fun z ⟨t, ht, hz⟩ h1' h2' => hdis z (hz ▸ hpK t ht.1 ht.2) h1' h2') ⟨x, ⟨0, ⟨le_refl _, le_of_lt zero_lt_one⟩, h0⟩, hxU⟩
    ⟨y, ⟨1, ⟨le_of_lt zero_lt_one, le_refl _⟩, h1⟩, hyV⟩
```

把 `hI` 套在同一對 `U, V` 上，逐一提供條件：

- **覆蓋**：`p([0, 1])` 中的點 `z = p t`，`t ∈ [0, 1]`。由 `hpK`，`p t ∈ K`，再由 `hcov`，`p t ∈ U ∨ p t ∈ V`。`hz ▸` 把 `p t` 換成 `z`。
- **不重疊**：同理，`z ∈ K`，所以 `hdis` 適用。
- **`U` 那塊非空**：`x = p 0` 在像中（`t = 0 ∈ [0, 1]`，`h0 : p 0 = x`），且 `x ∈ U`。
- **`V` 那塊非空**：`y = p 1` 在像中，且 `y ∈ V`。

`hI` 於是給出 `False`，證明完成。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `prodTop` (def) | 乘積拓樸：每點都被一個在集合內的開盒包住 | 交用 `(A ∩ A') × (B ∩ B')`，聯集沿用成員的開盒 |
| `continuous_fst` | 第一投影 `(a, b) ↦ a` 連續 | `U` 的原像中每點用開盒 `U × univ` |
| `continuous_snd` | 第二投影 `(a, b) ↦ b` 連續 | 開盒 `univ × U` |
| `quotTop` (def) | 商拓樸：`V` 開 ⟺ `q⁻¹(V)` 開 | 聯集需先證「聯集的原像 = 原像的聯集」 |
| `continuous_quot` | `q : α → β` 對商拓樸連續 | 按定義：`fun _ h => h` |
| `PathConnected` (def) | 任兩點有在 `K` 內、連續的道路 `p`（`p 0 = x`、`p 1 = y`） | 定義 |

## 本章值得注意的 Lean 寫法

- **積型別 `α × β`**：元素是序對 `(a, b)`，分量用 `.1`、`.2`（也可寫 `.fst`、`.snd`）。
- **`Set.ext`**：集合外延性——兩個集合相等，只要它們有相同的成員。`apply Set.ext; intro z; constructor` 是證集合相等的標準開頭。
- **`rintro ⟨W, ⟨A, B, _, _, hsub, rfl⟩, ⟨h1, h2⟩⟩`**：`intro` 加上樣式拆解。`rfl` 樣式把等式 `W = …` 直接代入；`_` 表示「這個成分我不需要命名」。
- **`show T.IsOpen (preimage q (sUnion S))`**：`show` 把目標換成一個「按定義相等」但寫法不同的形式，讓後面的 `rw [e]` 能找到要改寫的地方。
- **定義相等的威力**：`continuous_quot` 和 `quot_universal` 的證明幾乎什麼都沒做（`fun _ h => h`），因為 Lean 會自動展開定義，看出兩邊相同。
- **`show (0 : Real) ≤ 1 from le_of_lt zero_lt_one`**：`show 型別 from 證明` 是「給這個證明標註它證的是什麼」的寫法，幫助 Lean 推斷型別。
- **`hz ▸ …`**：用等式 `hz : p t = z` 改寫一個證明的型別。

## 小結

本章給了兩種造新拓樸空間的方法——乘積拓樸與商拓樸——並各自證明了泛性質（乘積只證了「分量連續 ⇒ 配對連續」的方向）；最後把第 83 章的結果組合成「道路連通 ⇒ 連通」。下一章第 85 章（`MetricCompact`）`import Minilib.ProdTop`，轉向度量空間中的緊緻性，證明「序列緊緻 ⇒ 完全有界、完備」。
