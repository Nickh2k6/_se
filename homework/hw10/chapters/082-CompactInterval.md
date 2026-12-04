# 第 82 章　CompactInterval：閉區間是緊緻的、子空間拓樸

> 原始檔：`Minilib/CompactInterval.lean`（約 73 行）　依賴：`GenTopology`（第 81 章；間接用到第 14 章 `RealAnalysis` 的 `interval_induction`）　新增公理：無

## 本章重點

這一章證明了一個拓樸學的經典結果：**實數上的閉區間 `[a, b]` 是緊緻的**（Heine–Borel 定理的「開覆蓋」版本），定理名稱是 `compact_Icc`。證明的關鍵是第 14 章的「區間歸納原理」`interval_induction`，它背後靠的是實數的完備性（上確界存在）。

除此之外，本章還定義了**子空間拓樸** `subspace`：給一個拓樸空間和其中一個子集 `A`，讓 `A` 自己也變成拓樸空間；並證明「把 `A` 的點放回原空間」這個包含映射是連續的（`continuous_val`）。

下一章（第 83 章 `Connected`）會用同樣的「區間歸納」手法證明 `[a, b]` 是連通的，可以把兩章對照著讀。

## 數學背景

### 什麼是「緊緻」？

在第 81 章我們看過：

- **開覆蓋**（open cover）：一族開集 `S`，它們的聯集把集合 `K` 整個蓋住。
- **有限子覆蓋**：從 `S` 裡只挑**有限多個**集合，仍然能把 `K` 蓋住。
- **緊緻**（compact）：`K` 的**每一個**開覆蓋都有有限子覆蓋。

直覺上，緊緻集是「有限性」在無窮集合上的替代品。例如開區間 `(0, 1)` **不是**緊緻的：用開集族 `{(1/n, 1) : n = 2, 3, …}` 可以蓋住它，但挑有限個永遠只蓋到 `(1/N, 1)`，漏掉靠近 0 的點。閉區間 `[0, 1]` 就不會出這種問題——這正是本章要證明的事。

### 紙筆證明的想法（「往右推」論證）

設 `S` 是 `[a, b]` 的一個開覆蓋。定義性質

> `P(x)`：「`[a, x]` 可以被 `S` 中有限多個集合蓋住」。

我們想證明 `P(b)`。

1. **起點**：`P(a)` 成立——`[a, a] = {a}` 只有一個點，而 `a` 在某個覆蓋集 `U` 裡，所以用 `[U]` 一個集合就夠了。
2. **往右延伸**：對 `[a, b]` 裡任一點 `s`，`s` 在某個開集 `U ∈ S` 裡；因為 `U` 是開集，存在 `δ > 0` 使得整個區間 `(s − δ, s + δ)` 都在 `U` 裡。於是如果 `[a, x]` 已經被有限個集合 `L` 蓋住（其中 `x` 在 `s` 左邊、距離小於 `δ`），那麼把 `U` 加進去，`U :: L` 就能蓋住 `[a, t]`，其中 `t` 是 `s` 右邊距離小於 `δ` 的任一點。
3. **完備性收尾**：第 14 章的 `interval_induction` 正好就是這種「起點成立＋每點附近能往右推 ⇒ 推到終點」的原理。它的證明是取 `{x ∈ [a,b] | P x}` 的上確界，說明上確界只能是 `b`。

### 子空間拓樸

若 `T` 是 `α` 上的拓樸，`A ⊆ α`，那麼在 `A` 上定義：

> `V ⊆ A` 是開集 ⟺ 存在 `α` 中的開集 `U`，使得 `V = U ∩ A`。

例如在 `A = [0, 1]` 裡，`[0, 1/2)` 是開集，因為它等於 `(−1, 1/2) ∩ [0, 1]`，雖然它在整條實數線上不是開集。

## 定義與符號

### `subspace`：子空間拓樸

```lean
/-- **子空間拓樸**：`A` 上的開集是某個開集與 `A` 的交（以 `Subtype` 表示）。 -/
def subspace {α : Type} (T : TopSpace α) (A : Set α) : TopSpace {x // x ∈ A} where
  IsOpen V := ∃ U, T.IsOpen U ∧ ∀ x : {x // x ∈ A}, x ∈ V ↔ x.1 ∈ U
  open_univ := ⟨univ, T.open_univ, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩
  open_inter s t := fun ⟨U, hU, hs⟩ ⟨U', hU', ht⟩ =>
    ⟨U ∩ U', T.open_inter _ _ hU hU', fun x => ⟨fun ⟨h1, h2⟩ => ⟨(hs x).mp h1, (ht x).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨(hs x).mpr h1, (ht x).mpr h2⟩⟩⟩
  open_sUnion S hS := by
    -- 對每個 `V ∈ S` 選一個 `U`
    refine ⟨sUnion fun U => T.IsOpen U ∧ ∃ V, S V ∧ ∀ x : {x // x ∈ A}, x ∈ V ↔ x.1 ∈ U,
      T.open_sUnion _ fun U hU => hU.1, fun x => ⟨fun ⟨V, hV, hx⟩ => ?_, fun ⟨U, ⟨_, V, hV, hiff⟩, hx⟩ => ?_⟩⟩
    · obtain ⟨U, hU, hiff⟩ := hS V hV
      exact ⟨U, ⟨hU, V, hV, hiff⟩, (hiff x).mp hx⟩
    · exact ⟨V, hV, (hiff x).mpr hx⟩
```

逐項說明：

- **型別 `{x // x ∈ A}`**：這叫 **子型別**（Subtype），意思是「`α` 中屬於 `A` 的元素」所組成的新型別。它的元素是一對 `⟨x, hx⟩`，`x.1` 取出原本的點，`x.2` 是「`x ∈ A`」的證明。因為第 81 章的 `TopSpace` 是建立在整個型別上的，要讓 `A` 變成拓樸空間，就得先把 `A` 變成一個型別。
- **`IsOpen V`**：`V` 是開集 ⟺ 存在 `T` 中的開集 `U`，使得對子空間中每個點 `x`，「`x ∈ V` ⟺ `x.1 ∈ U`」。這就是「`V = U ∩ A`」的寫法。
- **`open_univ`**：整個子空間是開集——取 `U = univ`（全集）即可。
- **`open_inter`**：兩個子空間開集的交仍是開集——若 `V₁ = U ∩ A`、`V₂ = U' ∩ A`，那 `V₁ ∩ V₂ = (U ∩ U') ∩ A`，而 `U ∩ U'` 在 `T` 中是開集。
- **`open_sUnion`**：任意多個子空間開集的聯集仍是開集。這裡的技巧是：不去「為每個 `V` 選一個 `U`」（那需要選擇公理），而是直接把**所有**「能代表 `S` 中某個 `V`」的開集 `U` 全部聯集起來。這個大聯集在 `T` 中是開集，而且和 `A` 的交恰好等於 `S` 的聯集。兩個 `?_` 分別證明兩個方向的包含。

> 雖然註解寫「對每個 `V ∈ S` 選一個 `U`」，但實際程式碼用的是上面說的「全部聯集起來」的做法，沒有用到 `Classical.choose`。

## 招牌定理精講

### 定理：`Minilib.TopSp.compact_Icc`

- **Lean 敘述**：

```lean
theorem compact_Icc {a b : Real} (hab : a ≤ b) :
    (metricTop Real Real).IsCompact (fun x => a ≤ x ∧ x ≤ b) := by
```

- **白話翻譯**：
  - `a b : Real`：兩個實數；`hab : a ≤ b` 要求區間非空。
  - `metricTop Real Real`：第 81 章定義的**度量拓樸**——第一個 `Real` 是「距離取值的有序域」，第二個 `Real` 是「空間本身」。實數的距離是 `dist x y = |x − y|`（第 13 章的 `instDistSpaceSelf`），開集就是「每一點都有一個小球在裡面」的集合，也就是我們熟悉的實數線上的開集。
  - `fun x => a ≤ x ∧ x ≤ b`：集合 `[a, b]`（在本庫中集合就是「回傳命題的函式」，見第 11 章）。
  - 結論：**在一般實數拓樸下，閉區間 `[a, b]` 是緊緻的。**

- **證明思路**：就是上面「數學背景」裡的三步：先對每個點找出一個覆蓋開集與一個 `δ`-球（`hloc`），再用 `interval_induction` 以性質 `P(x) =「[a, x] 被有限子覆蓋蓋住」` 從 `a` 推到 `b`。

- **Lean 證明逐段解說**：

**第一段：拆開「緊緻」的定義，準備局部資訊。**

```lean
  intro S hS hcov
  -- 每一點都在某個覆蓋集裡，且有 `δ`-球
  have hloc : ∀ s, a ≤ s → s ≤ b → ∃ U δ, S U ∧ 0 < δ ∧ ∀ y, LinearOrderedField.abs (y - s) < δ → y ∈ U :=
    fun s h1 h2 => by
      obtain ⟨U, hU, hsU⟩ := hcov ⟨h1, h2⟩
      obtain ⟨δ, hδ, hb⟩ := hS U hU s hsU
      exact ⟨U, δ, hU, hδ, fun y hy => hb y (by rw [dist_eq_abs]; exact hy)⟩
```

`IsCompact` 的定義是「對所有開覆蓋 `S`……」，所以先 `intro` 三個東西：覆蓋 `S`、「`S` 的每個成員都是開集」`hS`、「`[a,b]` 被 `S` 的聯集包含」`hcov`。

接著建立輔助事實 `hloc`：區間中每一點 `s` 都落在某個 `U ∈ S` 裡（由 `hcov`），而 `U` 是度量開集，所以有 `δ > 0` 讓 `|y − s| < δ` 的點都在 `U` 裡（由 `hS`）。這裡 `rw [dist_eq_abs]` 把抽象的 `dist y s` 改寫成 `|y − s|`。

**第二段：呼叫區間歸納原理，設定性質 `P` 與起點。**

```lean
  have key := interval_induction hab
    (fun x => ∃ L : List (Set Real), (∀ s, s ∈ L → S s) ∧ ∀ y, a ≤ y → y ≤ x → y ∈ TopSpace.lUnion L)
    (by
      obtain ⟨U, δ, hU, _, hb⟩ := hloc a (le_refl a) hab
      refine ⟨[U], fun s hs => by rw [List.mem_singleton.mp hs]; exact hU, fun y h1 h2 => ?_⟩
      have : y = a := le_antisymm _ _ h2 h1
      exact Or.inl (hb y (by rw [this, sub_self, abs_of_nonneg (le_refl 0)]; grind)))
```

性質 `P(x)` 寫成：「存在一個集合串列 `L`，`L` 裡每個集合都屬於 `S`，而且 `[a, x]` 的每個點都在 `L` 的聯集 `lUnion L` 中」。本庫用 **串列**（`List`）來表示「有限多個」，`lUnion` 是第 81 章定義的串列聯集。

起點 `P(a)`：取 `a` 所在的覆蓋集 `U`，用單元素串列 `[U]`。若 `a ≤ y ≤ a` 則 `y = a`（`le_antisymm`），而 `|a − a| = 0 < δ`，所以 `a ∈ U`。`Or.inl` 表示「在 `U ∪ lUnion []` 的左半邊」。

**第三段：往右延伸的步驟。**

```lean
    (fun s h1 h2 => by
      obtain ⟨U, δ, hU, hδ, hb⟩ := hloc s h1 h2
      refine ⟨δ, hδ, fun x hx1 hx2 hxa ⟨L, hL, hcovL⟩ t ht1 ht2 ht3 => ⟨U :: L, ?_, fun y hy1 hy2 => ?_⟩⟩
      · intro V hV; rcases List.mem_cons.mp hV with e | hV'
        · exact e ▸ hU
        · exact hL V hV'
      · by_cases hyx : y ≤ x
        · exact Or.inr (hcovL y hy1 hyx)
        · exact Or.inl (hb y (by grind [LinearOrderedField.abs])))
```

`interval_induction` 要求：對每個 `s ∈ [a, b]` 給一個 `δ > 0`，使得只要 `(s − δ, s]` 裡有某個 `x` 滿足 `P(x)`，則 `[s, s + δ)`（不超過 `b`）裡每個 `t` 都滿足 `P(t)`。

- 用 `hloc s` 取出 `s` 附近的 `U` 和 `δ`。
- 新串列是 `U :: L`（把 `U` 放到 `L` 前面）。
- 第一個 `?_`：新串列的成員都屬於 `S`——是 `U` 的話用 `hU`，否則是 `L` 的成員，用 `hL`。
- 第二個 `?_`：`[a, t]` 中每個 `y` 都被蓋住。分兩種情況（`by_cases`）：
  - `y ≤ x`：本來就被 `L` 蓋住（`Or.inr`，在後半段）。
  - `y > x`：這時 `s − δ < x < y ≤ t < s + δ`，所以 `|y − s| < δ`，`y ∈ U`（`Or.inl`）。這個不等式推理交給 `grind [LinearOrderedField.abs]`，它會展開絕對值的定義後做線性不等式推理。

**第四段：收尾。**

```lean
  obtain ⟨L, hL, hcovL⟩ := key
  exact ⟨L, hL, fun y hy => hcovL y hy.1 hy.2⟩
```

`key` 就是 `P(b)`：存在有限串列 `L` 蓋住 `[a, b]`。這正好是緊緻定義要的結論。

---

### 定理：`Minilib.TopSp.continuous_val`

- **Lean 敘述**：

```lean
theorem continuous_val {α : Type} (T : TopSpace α) (A : Set α) :
    Continuous (subspace T A) T (fun x => x.1) :=
```

- **白話翻譯**：給定拓樸空間 `(α, T)` 和子集 `A`，從子空間 `A`（用子空間拓樸）到原空間 `α` 的**包含映射** `x ↦ x.1`（把子型別的元素「拆包」成原本的點）是連續的。
- **證明思路**：連續的定義是「開集的原像是開集」。若 `V` 在 `α` 中是開集，它在包含映射下的原像就是 `V ∩ A`——依子空間拓樸的定義，這本來就是開集（取 `U = V`）。
- **Lean 證明逐段解說**：

```lean
  fun V hV => ⟨V, hV, fun _ => Iff.rfl⟩
```

只有一行：對開集 `V`（`hV` 是它開的證明），給出子空間開集的三個見證：`U := V`、`U` 是開的（`hV`）、「`x` 在原像中 ⟺ `x.1 ∈ V`」——這兩邊按定義完全相同，所以用 `Iff.rfl`（若且唯若的自反性）。

## 其他定理一覽

本章只有上面兩個定理和一個定義，沒有其他輔助引理。

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `subspace` (def) | `A` 上的子空間拓樸：開集 = 原空間開集與 `A` 的交 | 逐一驗證三條拓樸公理；任意聯集用「把所有代表開集聯集起來」避開選擇 |
| `compact_Icc` | `[a, b]` 在實數度量拓樸中是緊緻的 | `interval_induction` 加上「把 `s` 附近的開集加進串列」 |
| `continuous_val` | 子空間到原空間的包含映射連續 | 原像就是 `V ∩ A`，按定義是開集 |

## 本章值得注意的 Lean 寫法

- **子型別 `{x // x ∈ A}`**：從 `α` 中挑出滿足條件的元素組成新型別。元素寫成 `⟨x, hx⟩`，用 `.1` 取值、`.2` 取證明。
- **`structure` 實例用 `where` 逐欄填寫**：`def subspace … : TopSpace … where IsOpen V := … open_univ := …`，每一行填 `TopSpace` 的一個欄位（欄位見第 81 章）。
- **匿名建構子的樣式比對 `fun ⟨U, hU, hs⟩ ⟨U', hU', ht⟩ => …`**：在 `fun` 的參數處直接把「存在 … 且 …」拆開成各部分。
- **`refine ⟨…, ?_, …⟩`**：先給出部分答案，`?_` 的地方留成新的子目標，之後用 `·` 逐一證明。
- **`rcases List.mem_cons.mp hV with e | hV'`**：`V ∈ U :: L` 等價於「`V = U` 或 `V ∈ L`」，`rcases … with e | hV'` 把「或」拆成兩種情況。
- **`e ▸ hU`**：`▸` 是「用等式 `e` 改寫後套用」，這裡把 `S U` 改寫成 `S V`。
- **`by_cases hyx : y ≤ x`**：對命題 `y ≤ x` 成立與否分情況討論（古典邏輯）。
- **`grind [LinearOrderedField.abs]`**：`grind` 是自動化 tactic；方括號中給它額外可以展開的定義，這裡讓它展開絕對值，以處理 `|y − s| < δ`。
- **`Or.inl` / `Or.inr`**：`lUnion (U :: L) = U ∪ lUnion L`，而 `x ∈ A ∪ B` 就是「`x ∈ A` 或 `x ∈ B`」，所以用 `Or.inl` 表示屬於左邊、`Or.inr` 表示屬於右邊。

## 小結

本章用「區間歸納原理」（背後是實數的完備性）證明了 `[a, b]` 是緊緻的，這是 Heine–Borel 定理在一維的核心情形；另外定義了子空間拓樸並證明包含映射連續。下一章第 83 章（`Connected`）直接 `import Minilib.CompactInterval`，並用與 `compact_Icc` 幾乎相同的區間歸納手法證明區間是連通的；之後的乘積拓樸（第 84 章）、度量空間緊緻性（第 85 章）等章也沿著這條依賴鏈往下發展。（以目前的原始碼來看，`compact_Icc`、`subspace`、`continuous_val` 這三個名稱沒有在其他模組中被直接引用，它們本身就是這一層的成果。）
