# 第 119 章　Caratheodory：Carathéodory 可測集構成代數

> 原始檔：`Minilib/Caratheodory.lean`（約 93 行）　依賴：`OuterMeasure`（第 115 章）　新增公理：無

## 本章重點

本章定義 **Carathéodory 可測（Carathéodory measurable）**：一個集合 `s`，如果它能把**任何**集合 `t` 的外測度「乾淨地切成兩半」——`μ*(t) = μ*(t ∩ s) + μ*(t \ s)`——就叫可測。

接著證明這些可測集合對「空集、全集、補集、聯集、交集、差集」都封閉，也就是說它們構成一個 **代數（algebra of sets）**。最後證明關鍵的可加性引理 `add_inter`：可測集 `s₁` 與跟它不相交的 `s₂`，在任何 `t` 裡面的外測度可以相加。

本章是「由外測度造出測度」這套 **Carathéodory 建構** 的前半段。第 120 章（`CaraTheorem`）會把「代數」升級成「σ-代數」，並證明外測度限制在可測集上是可數可加的測度；第 121 章（`LebesgueMeasure`）再把它用在勒貝格外測度上，得到勒貝格測度。

## 數學背景

### 外測度的問題

第 115 章的 **外測度（outer measure）** `μ*` 是一個「替**所有**集合指定大小」的函數，滿足：

1. `μ*(∅) = 0`；
2. **單調**：`s ⊆ t ⇒ μ*(s) ≤ μ*(t)`；
3. **可數次可加**：`μ*(⋃ Aₙ) ≤ ∑ μ*(Aₙ)`。

注意第 3 條只有「`≤`」。我們真正想要的「測度」應該滿足「不相交的集合，大小要相加」——也就是等號。對**所有**集合要求等號是做不到的（勒貝格外測度在某些非常病態的集合上會出問題），所以要篩選出「表現良好」的集合。

### Carathéodory 的篩選標準

Carathéodory 的想法非常巧妙：**一個集合 `s` 是好的，如果用它去切任何東西都不會「多算」。**

```
s 可測  ⟺  對每個集合 t：μ*(t) = μ*(t ∩ s) + μ*(t \ s)
```

這裡 `t ∩ s` 是 `t` 在 `s` 裡面的部分，`t \ s`（差集）是 `t` 在 `s` 外面的部分。可以把 `t` 想成一把「測試用的尺」：不管拿哪把尺來量，`s` 切開後兩塊的大小加起來都剛好等於原來的大小。

因為次可加性已經保證 `μ*(t) ≤ μ*(t ∩ s) + μ*(t \ s)`，所以只需檢查反方向的 `≥`——這就是 `isCara_of_le`。

### 什麼是「代數」？

一族集合叫做 **（集合的）代數**，意思是它包含空集，而且對補集和**有限**聯集封閉（因此也對交集、差集封閉）。與「σ-代數」（第 27 章）的差別在於：σ-代數要對**可數無限**聯集封閉，代數只要求有限聯集。本章先證到「代數」，下一章再補上「可數」。

### 聯集封閉性的紙筆證明（本章最核心的計算）

設 `s₁`、`s₂` 都可測，要證 `s₁ ∪ s₂` 可測。任取 `t`：

1. 用 `s₁` 切 `t`：`μ*(t) = μ*(t ∩ s₁) + μ*(t \ s₁)`。
2. 用 `s₂` 切 `t \ s₁`：`μ*(t \ s₁) = μ*((t \ s₁) ∩ s₂) + μ*((t \ s₁) \ s₂)`。
3. 注意 `(t \ s₁) \ s₂ = t \ (s₁ ∪ s₂)`，而 `(t ∩ s₁) ∪ ((t \ s₁) ∩ s₂) = t ∩ (s₁ ∪ s₂)`。
4. 次可加：`μ*(t ∩ (s₁ ∪ s₂)) ≤ μ*(t ∩ s₁) + μ*((t \ s₁) ∩ s₂)`。
5. 合起來：`μ*(t ∩ (s₁ ∪ s₂)) + μ*(t \ (s₁ ∪ s₂)) ≤ μ*(t ∩ s₁) + μ*((t \ s₁) ∩ s₂) + μ*((t \ s₁) \ s₂) = μ*(t)`。

## 定義與符號

本章在 `namespace OuterMeasure` 裡，以 `variable (m : OuterMeasure α)` 宣告一個固定的外測度 `m`，`m.μ` 是它的集合函數。所以底下的 `m.IsCara s` 讀作「`s` 對外測度 `m` 是 Carathéodory 可測的」。

```lean
/-- **Carathéodory 可測**。 -/
def IsCara (s : Set α) : Prop := ∀ t, m.μ t = m.μ (t ∩ s) + m.μ (t \ s)
```

- `α`：底空間的型別（例如 `Real`）。
- `s : Set α`：要檢查的集合。
- 定義內容：對每個「測試集合」`t`，外測度都能被 `s` 切成兩半相加。

沿用的符號：`∩` 交集、`∪` 聯集、`\` 差集、`compl s` 補集、`univ` 全集、`∅` 空集（第 11 章 `Set`）。另外，本庫的 `t \ s` 在定義上就等於 `t ∩ compl s`（證明中的 `rfl` 可看出）。第 115 章提供的 `m.union_le s t : m.μ (s ∪ t) ≤ m.μ s + m.μ t`（有限次可加）與 `m.empty : m.μ ∅ = 0` 會一直用到。

## 招牌定理精講

### 定理：`Minilib.MeasureTheory.OuterMeasure.isCara_union`

- **Lean 敘述**：

```lean
theorem isCara_union {s₁ s₂ : Set α} (h1 : m.IsCara s₁) (h2 : m.IsCara s₂) : m.IsCara (s₁ ∪ s₂) :=
```

- **白話翻譯**：`s₁` 和 `s₂` 都是 Carathéodory 可測的（`h1`、`h2`），則它們的聯集 `s₁ ∪ s₂` 也是。

- **證明思路**：見上面「聯集封閉性的紙筆證明」五步。

- **Lean 證明逐段解說**：

```lean
  m.isCara_of_le fun t => by
    have a1 := h1 t
    have a2 := h2 (t \ s₁)
```

- 先套 `isCara_of_le`：只需證 `μ*(t ∩ (s₁ ∪ s₂)) + μ*(t \ (s₁ ∪ s₂)) ≤ μ*(t)`。
- `a1`：用 `s₁` 切 `t`（第 1 步）。
- `a2`：用 `s₂` 切 `t \ s₁`（第 2 步）。

```lean
    have e1 : (t ∩ s₁) ∪ ((t \ s₁) ∩ s₂) = t ∩ (s₁ ∪ s₂) := Set.ext fun a =>
      ⟨fun h => h.elim (fun h => ⟨h.1, Or.inl h.2⟩) (fun h => ⟨h.1.1, Or.inr h.2⟩),
       fun h => Classical.byCases (fun hs : a ∈ s₁ => Or.inl ⟨h.1, hs⟩)
         (fun hs => Or.inr ⟨⟨h.1, hs⟩, h.2.elim (fun h' => absurd h' hs) id⟩)⟩
    have e2 : (t \ s₁) \ s₂ = t \ (s₁ ∪ s₂) := Set.ext fun _ =>
      ⟨fun h => ⟨h.1.1, fun h' => h'.elim h.1.2 h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2 (Or.inl h')⟩, fun h' => h.2 (Or.inr h')⟩⟩
```

- 這兩個是第 3 步的集合恆等式。`Set.ext fun a => ⟨→方向, ←方向⟩`：兩個集合相等，等於「每個元素 `a` 屬於左邊 ⟺ 屬於右邊」。
- `e1` 的「←」方向需要分情況「`a ∈ s₁` 或不是」，這用 `Classical.byCases`（排中律）。
- `h.elim f g`：對「或」做分情況（`h : P ∨ Q`，左邊情況用 `f`、右邊用 `g`）。

```lean
    have b := m.union_le (t ∩ s₁) ((t \ s₁) ∩ s₂)
    rw [e1] at b; rw [e2] at a2
    grind
```

- `b`：次可加（第 4 步）；用 `e1` 把左邊改寫成 `μ*(t ∩ (s₁ ∪ s₂))`。
- 用 `e2` 把 `a2` 裡的 `(t \ s₁) \ s₂` 改成 `t \ (s₁ ∪ s₂)`。
- 剩下的是 `a1`、`a2`、`b` 三條式子的線性組合（第 5 步），`grind` 自動完成。

---

### 定理：`Minilib.MeasureTheory.OuterMeasure.add_inter`

- **Lean 敘述**：

```lean
theorem add_inter {s₁ s₂ : Set α} (h1 : m.IsCara s₁) (hd : ∀ a, a ∈ s₁ → a ∈ s₂ → False) (t : Set α) :
    m.μ (t ∩ (s₁ ∪ s₂)) = m.μ (t ∩ s₁) + m.μ (t ∩ s₂) := by
```

- **白話翻譯**：
  - `h1`：`s₁` 可測（`s₂` **不需要**可測！）。
  - `hd`：`s₁` 和 `s₂` 不相交（沒有元素同時屬於兩者）。
  - `t`：任意測試集合。
  - 結論：`t ∩ (s₁ ∪ s₂)` 的外測度等於 `t ∩ s₁` 與 `t ∩ s₂` 的外測度之和。
  - 取 `t = univ` 就得到 `μ*(s₁ ∪ s₂) = μ*(s₁) + μ*(s₂)`——**有限可加性**。帶著 `t` 的版本在下一章證明可數可加時非常好用。

- **證明思路**：直接把可測的定義套在測試集合 `t ∩ (s₁ ∪ s₂)` 上：
  - `(t ∩ (s₁ ∪ s₂)) ∩ s₁ = t ∩ s₁`；
  - `(t ∩ (s₁ ∪ s₂)) \ s₁ = t ∩ s₂`（因為 `s₂` 跟 `s₁` 不相交，拿掉 `s₁` 後剩下的恰好是 `s₂` 的部分）。

- **Lean 證明逐段解說**：

```lean
  have := h1 (t ∩ (s₁ ∪ s₂))
  have e1 : t ∩ (s₁ ∪ s₂) ∩ s₁ = t ∩ s₁ := Set.ext fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
  have e2 : (t ∩ (s₁ ∪ s₂)) \ s₁ = t ∩ s₂ := Set.ext fun a =>
    ⟨fun h => ⟨h.1.1, h.1.2.elim (fun h' => absurd h' h.2) id⟩, fun h => ⟨⟨h.1, Or.inr h.2⟩, fun h' => hd a h' h.2⟩⟩
  rw [e1, e2] at this; exact this
```

- 第一行：`s₁` 的可測性套在 `t ∩ (s₁ ∪ s₂)` 上。
- `e1`、`e2`：上述兩個集合恆等式。`e2` 的「←」方向用到不相交假設 `hd`：`a ∈ s₂` 時 `a ∉ s₁`。
- 改寫後就是目標，`exact this`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `inter_union_diff` | `(t ∩ s) ∪ (t \ s) = t` | `Set.ext` 逐元素，用 `Classical.byCases` 分 `a ∈ s` 與否。 |
| `isCara_of_le` | 只要對所有 `t` 有 `μ*(t ∩ s) + μ*(t \ s) ≤ μ*(t)`，`s` 就可測 | 另一方向由 `union_le` 加上 `inter_union_diff` 給出，`grind` 合併。 |
| `isCara_empty` | 空集可測 | `t ∩ ∅ = ∅`、`t \ ∅ = t`，再用 `μ*(∅) = 0`。 |
| `isCara_compl` | `s` 可測 ⇒ 補集 `compl s` 可測 | `t ∩ compl s = t \ s`（定義上相同，`rfl`）、`t \ compl s = t ∩ s`，兩項交換即可。 |
| `isCara_univ` | 全集可測 | 全集是空集的補集。 |
| `isCara_inter` | 兩個可測集的交集可測 | De Morgan：`s₁ ∩ s₂ = compl (compl s₁ ∪ compl s₂)`，用補集與聯集封閉性。 |
| `isCara_diff` | 兩個可測集的差集可測 | `s₁ \ s₂ = s₁ ∩ compl s₂`，用交集與補集封閉性。 |

## 本章值得注意的 Lean 寫法

- **`variable (m : OuterMeasure α)` 搭配 `namespace OuterMeasure`**：在命名空間裡宣告一個共用參數，之後每個定理都自動帶著 `m`。因為命名空間叫 `OuterMeasure`，可以用「點記號」`m.IsCara s`、`m.isCara_union h1 h2` 呼叫，Lean 會自動把 `m` 填進去。
- **`Set.ext fun a => ⟨…, …⟩`**：證明兩個集合相等的標準寫法——對每個元素證明雙向包含。
- **`h.elim f g`**：`h : P ∨ Q` 時，`Or.elim` 分兩種情況處理。`Or.inl` / `Or.inr` 則是**構造**「或」的左邊／右邊。
- **`Classical.byCases (fun hs : a ∈ s => …) (fun hs => …)`**：排中律分情況，在 term 模式下的寫法（相當於 tactic 的 `by_cases`）。
- **`absurd h' hs`**：已知 `h' : P` 與 `hs : ¬P`，可以推出任何東西。
- **`rw [e] at h`**：在假設 `h` 裡（而不是目標裡）做改寫。
- **term 模式證明**：很多定理沒有 `by`，而是直接寫出證明項（例如 `isCara_union` 開頭的 `m.isCara_of_le fun t => by …`）。

## 小結

本章定義了 Carathéodory 可測性，證明可測集構成一個代數，並得到「可測集上外測度有限可加」（`add_inter`）。下一章第 120 章（`CaraTheorem`，`import Minilib.Caratheodory`）會證明這些可測集其實構成 σ-代數，並且外測度在上面是可數可加的——也就是完整的 **Carathéodory 定理**。
