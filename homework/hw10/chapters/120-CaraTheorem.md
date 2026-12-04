# 第 120 章　CaraTheorem：Carathéodory 定理——從外測度造出測度

> 原始檔：`Minilib/CaraTheorem.lean`（約 132 行）　依賴：`Caratheodory`（第 119 章）、`MeasureCont`（第 105 章）　新增公理：無

## 本章重點

本章完成 **Carathéodory 定理**：給定任何外測度 `μ*`，

1. 所有 Carathéodory 可測集構成一個 **σ-代數**（`caraSigma`）；
2. `μ*` 限制在這些集合上是**可數可加**的，也就是一個真正的**測度**（`toMeasure`）。

招牌定理是 `isCara_iUnion`（可數聯集仍可測）與 `cara_countable_add`（兩兩不相交的可測集，外測度可數可加），兩者都靠一個關鍵估計 `cara_key`。

這是測度論的「造測度工廠」：第 121 章（`LebesgueMeasure`）會把它套在勒貝格外測度上，直接得到勒貝格測度。

## 數學背景

### 上一章做到哪裡？

第 119 章證明了可測集對**有限**次的集合運算封閉（是一個「代數」），而且在可測集上外測度**有限可加**。要升級成 σ-代數與測度，還缺：

- **可數聯集**仍可測；
- **可數可加**：`A₀, A₁, …` 兩兩不相交且可測 ⇒ `μ*(⋃ Aₙ) = ∑ μ*(Aₙ)`。

### 關鍵估計 `cara_key` 的紙筆證明

設 `A₀, A₁, …` 兩兩不相交、都可測，記 `U = ⋃ Aₙ`，`Fₙ = A₀ ∪ ⋯ ∪ Aₙ₋₁`（前 `n` 個的聯集）。任取測試集合 `t`。

1. **有限版本**：由上一章的有限可加，`μ*(t ∩ Fₙ) = ∑_{k<n} μ*(t ∩ Aₖ)`。
2. `Fₙ` 可測，用它切 `t`：`μ*(t) = μ*(t ∩ Fₙ) + μ*(t \ Fₙ)`。
3. 因為 `Fₙ ⊆ U`，所以 `t \ U ⊆ t \ Fₙ`，單調性給 `μ*(t \ U) ≤ μ*(t \ Fₙ)`。
4. 合起來：對每個 `n`，`∑_{k<n} μ*(t ∩ Aₖ) ≤ μ*(t) − μ*(t \ U)`。
5. 左邊部分和遞增且有上界，**單調收斂定理**（實數完備性）保證它收斂到某個 `L`，而且 `L ≤ μ*(t) − μ*(t \ U)`，也就是 `L + μ*(t \ U) ≤ μ*(t)`。
6. 另一方面 `t ∩ U = ⋃ (t ∩ Aₖ)`，可數次可加給 `μ*(t ∩ U) ≤ L`。

由 5、6：`μ*(t ∩ U) + μ*(t \ U) ≤ L + μ*(t \ U) ≤ μ*(t)`——這正是 `U` 可測所需要的不等式！

### 一般（未必不相交）的可數聯集

把任意一列可測集 `A₀, A₁, …` 改造成兩兩不相交：令 `Dₙ = Aₙ \ Fₙ`（`Aₙ` 扣掉前面出現過的部分）。

- 每個 `Dₙ` 可測（差集、有限聯集都可測）；
- `Dₙ` 兩兩不相交；
- `⋃ Dₙ = ⋃ Aₙ`（任一點都屬於「它第一次出現的那個 `Aₙ`」對應的 `Dₙ`）。

於是套用不相交的版本即可。這是測度論裡極常見的「**不交化**」技巧。

### 可數可加

把 `cara_key` 用在 `t = U` 本身：`t ∩ Aₖ = Aₖ`、`t \ U = ∅`、`t ∩ U = U`，兩個不等式變成 `L ≤ μ*(U)` 與 `μ*(U) ≤ L`，所以 `∑ μ*(Aₖ) = L = μ*(U)`。

## 定義與符號

### `finU`：前 `n` 個集合的聯集

```lean
/-- 前 `n` 個集合的聯集 `A₀ ∪ ⋯ ∪ Aₙ₋₁`。 -/
def finU (A : Nat → Set α) : Nat → Set α
  | 0 => ∅
  | n + 1 => finU A n ∪ A n
```

- 遞迴定義：`finU A 0 = ∅`，`finU A (n+1) = finU A n ∪ A n`。所以 `finU A n = A₀ ∪ ⋯ ∪ Aₙ₋₁`，就是上面的 `Fₙ`。

### `caraSigma`：Carathéodory σ-代數

```lean
/-- **Carathéodory 的 σ-代數**。 -/
def caraSigma : SigmaAlgebra α where
  meas := m.IsCara
  univ_meas := m.isCara_univ
  compl_meas _ h := m.isCara_compl h
  iUnion_meas _ h := m.isCara_iUnion h
```

`SigmaAlgebra α`（第 27 章）是一個結構，要填四個欄位：

- `meas`：哪些集合算「可測」——這裡就是 `m.IsCara`；
- `univ_meas`：全集可測（上一章 `isCara_univ`）；
- `compl_meas`：補集封閉（上一章 `isCara_compl`）；
- `iUnion_meas`：可數聯集封閉（本章 `isCara_iUnion`）。

### `toMeasure`：Carathéodory 測度

```lean
/-- **Carathéodory 定理**：外測度限制在可測集上是測度。 -/
def toMeasure : FiniteMeasure m.caraSigma where
  μ := m.μ
  nonneg s _ := m.nonneg s
  empty := m.empty
  countable_add _ hA hp := m.cara_countable_add hA hp
```

`FiniteMeasure M`（第 104 章）是「定義在 σ-代數 `M` 上的實數值測度」，四個欄位：集合函數 `μ`、非負、空集測度為 0、**可數可加**（兩兩不交的可測列，`∑ μ(Aₙ)` 收斂到 `μ(⋃ Aₙ)`）。這裡 `μ` 直接沿用外測度 `m.μ`，可數可加由 `cara_countable_add` 提供。

### 沿用的符號

- `Pairwise A`（第 104 章）：`∀ i j, i ≠ j → ∀ a, a ∈ A i → a ∈ A j → False`，也就是集合列兩兩不相交。
- `iUnion A`：可數聯集 `⋃ₙ Aₙ`。`a ∈ iUnion A` 的意思是 `∃ k, a ∈ A k`。
- `HasSum u S`、`partialSum`（第 18 章）。
- 本章同樣在 `namespace OuterMeasure` 內用 `variable (m : OuterMeasure α)`。

## 招牌定理精講

### 定理：`Minilib.MeasureTheory.OuterMeasure.cara_key`

- **Lean 敘述**：

```lean
theorem cara_key {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) (hp : Pairwise A) (t : Set α) :
    ∃ L, HasSum (fun k => m.μ (t ∩ A k)) L ∧ L + m.μ (t \ iUnion A) ≤ m.μ t ∧ m.μ (t ∩ iUnion A) ≤ L := by
```

- **白話翻譯**：
  - `hA`：每個 `Aₙ` 都可測；`hp`：兩兩不相交；`t`：任意測試集合。
  - 結論：存在 `L`，使得
    1. 級數 `∑ μ*(t ∩ Aₖ)` 收斂到 `L`；
    2. `L + μ*(t \ ⋃Aₙ) ≤ μ*(t)`；
    3. `μ*(t ∩ ⋃Aₙ) ≤ L`。

- **證明思路**：上面「關鍵估計」的六步。

- **Lean 證明逐段解說**：

```lean
  have hb : ∀ n, partialSum (fun k => m.μ (t ∩ A k)) n ≤ m.μ t - m.μ (t \ iUnion A) := fun n => by
    have h1 := m.isCara_finU hA n t
    rw [m.measure_inter_finU hA hp t n] at h1
    have h2 : m.μ (t \ iUnion A) ≤ m.μ (t \ finU A n) :=
      m.mono (fun _ h => ⟨h.1, fun h' => h.2 (finU_subset_iUnion A n h')⟩)
    grind
```

- 對每個 `n` 證明部分和的上界（第 1–4 步）。
- `h1`：`Fₙ` 可測，切 `t`（第 2 步）；再用 `measure_inter_finU` 把 `μ*(t ∩ Fₙ)` 換成部分和（第 1 步）。
- `h2`：單調性（第 3 步）。`fun _ h => ⟨h.1, …⟩` 證明集合包含 `t \ U ⊆ t \ Fₙ`。
- `grind` 合併成第 4 步的不等式。

```lean
  obtain ⟨L, hL, _⟩ := monotone_convergence (partialSum_mono fun k => m.nonneg _) ⟨_, hb⟩
  refine ⟨L, hL, ?_, ?_⟩
  · have := lim_le_of_le hb hL; grind
  · rw [inter_iUnion]; exact m.iUnion_le _ L hL
```

- `monotone_convergence`（第 17 章）：遞增且有上界的數列收斂。部分和遞增是因為外測度非負（`m.nonneg`）。得到極限 `L`（第 5 步前半）。
- 第二個結論：`lim_le_of_le`（第 18 章）——每一項都 `≤ T`，極限也 `≤ T`（第 5 步後半）。
- 第三個結論：`inter_iUnion` 把 `t ∩ ⋃Aₖ` 改寫成 `⋃(t ∩ Aₖ)`，再用外測度的可數次可加 `iUnion_le`（第 6 步）。

---

### 定理：`Minilib.MeasureTheory.OuterMeasure.isCara_iUnion`

- **Lean 敘述**：

```lean
theorem isCara_iUnion {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) : m.IsCara (iUnion A) := by
```

- **白話翻譯**：每個 `Aₙ` 都可測（不必不相交），則可數聯集 `⋃ Aₙ` 也可測。

- **證明思路**：不交化。令 `Dₙ = Aₙ \ Fₙ`，證明 `Dₙ` 可測、兩兩不交、聯集與原來相同，再用不交版本 `isCara_iUnion_pairwise`（它本身就是 `cara_key` 的第 2、3 條加起來）。

- **Lean 證明逐段解說**：

```lean
  have hD : ∀ n, m.IsCara (A n \ finU A n) := fun n => m.isCara_diff (hA n) (m.isCara_finU hA n)
  have hp : Pairwise (fun n => A n \ finU A n) := fun i j hij a hi hj => by
    rcases Nat.lt_or_ge i j with h | h
    · exact hj.2 (mem_finU_of_lt hi.1 h)
    · exact hi.2 (mem_finU_of_lt hj.1 (by omega))
```

- `hD`：差集可測、`Fₙ` 可測（`isCara_finU`，對 `n` 歸納用聯集封閉性）。
- `hp`：兩兩不交。若 `i < j` 且 `a ∈ Aᵢ`，則 `a ∈ Fⱼ`（`mem_finU_of_lt`），所以 `a ∉ Dⱼ`；`i > j` 對稱。（`i = j` 的情況被 `hij : i ≠ j` 排除，`omega` 用它得到 `j < i`。）

```lean
  have hU : iUnion (fun n => A n \ finU A n) = iUnion A := Set.ext fun a => by
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, hn.1⟩
    · rintro ⟨n, hn⟩
      induction n using Nat.strongRecOn with
      | _ n ih =>
        exact Classical.byCases (fun h : a ∈ finU A n => let ⟨k, hk, hk'⟩ := mem_finU h; ih k hk hk')
          (fun h => ⟨n, hn, h⟩)
  have := m.isCara_iUnion_pairwise hD hp; rwa [hU] at this
```

- `⊆` 方向簡單：`Dₙ ⊆ Aₙ`。
- `⊇` 方向：已知 `a ∈ Aₙ`，要找某個 `Dₖ` 含 `a`。用**強歸納法**（`Nat.strongRecOn`：可以對所有比 `n` 小的數使用歸納假設）：
  - 若 `a ∈ Fₙ`，則 `a ∈ Aₖ` 對某個 `k < n`，由歸納假設 `ih k hk hk'` 完成；
  - 否則 `a ∈ Aₙ \ Fₙ = Dₙ`，直接給出 `⟨n, hn, h⟩`。
  - 這等於「找 `a` 第一次出現的位置」。
- 最後套用不交版本，再用 `hU` 改寫。`rwa` = `rw` 之後再 `assumption`（用現有假設關閉目標）。

---

### 定理：`Minilib.MeasureTheory.OuterMeasure.cara_countable_add`

- **Lean 敘述**：

```lean
theorem cara_countable_add {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) (hp : Pairwise A) :
    HasSum (fun n => m.μ (A n)) (m.μ (iUnion A)) := by
```

- **白話翻譯**：兩兩不相交的可測集列，`∑ μ*(Aₙ)` 收斂到 `μ*(⋃ Aₙ)`——可數可加性。

- **證明思路**：把 `cara_key` 用在 `t = ⋃ Aₙ` 上，兩個不等式夾出等式。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨L, hL, h1, h2⟩ := m.cara_key hA hp (iUnion A)
  have e1 : ∀ k, iUnion A ∩ A k = A k := fun k => Set.ext fun a => ⟨fun h => h.2, fun h => ⟨⟨k, h⟩, h⟩⟩
  have e2 : iUnion A \ iUnion A = (∅ : Set α) := Set.ext fun _ => ⟨fun h => h.2 h.1, fun h => absurd h id⟩
  have e3 : iUnion A ∩ iUnion A = iUnion A := Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  simp only [e1] at hL; rw [e2, m.empty] at h1; rw [e3] at h2
  have : L = m.μ (iUnion A) := by grind
  rwa [this] at hL
```

- `e1`、`e2`、`e3`：三個集合恆等式 `U ∩ Aₖ = Aₖ`、`U \ U = ∅`、`U ∩ U = U`。
- `simp only [e1] at hL`：在 `hL` 的 `fun k => …` 內部改寫（`rw` 進不去 `fun` 內部，所以用 `simp only`）。現在 `hL : HasSum (fun k => μ*(Aₖ)) L`。
- `h1` 變成 `L + 0 ≤ μ*(U)`，`h2` 變成 `μ*(U) ≤ L`，`grind` 得 `L = μ*(U)`。
- 把 `L` 換掉，就是目標。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `mem_finU` | `a ∈ finU A n` ⇒ 存在 `k < n` 使 `a ∈ Aₖ` | 對 `n` 遞迴，聯集用 `h.elim` 分兩種情況。 |
| `mem_finU_of_lt` | `a ∈ Aₖ` 且 `k < n` ⇒ `a ∈ finU A n` | 對 `n` 遞迴，分 `k < n` 或 `k = n`。 |
| `finU_subset_iUnion` | `finU A n ⊆ ⋃ A` | 由 `mem_finU`。 |
| `isCara_finU` | 每個 `Aₙ` 可測 ⇒ 每個 `finU A n` 可測 | 對 `n` 遞迴，用 `isCara_empty` 與 `isCara_union`（第 119 章）。 |
| `measure_inter_finU` | 可測、兩兩不交時 `μ*(t ∩ finU A n) = ∑_{k<n} μ*(t ∩ Aₖ)` | 對 `n` 遞迴，每步用第 119 章的 `add_inter`。 |
| `inter_iUnion` | `t ∩ ⋃ Aₖ = ⋃ (t ∩ Aₖ)` | `Set.ext`，直接重組匿名建構子。 |
| `isCara_iUnion_pairwise` | 兩兩不交的可測列，聯集可測 | `isCara_of_le` 加上 `cara_key` 的兩個不等式。 |
| `caraSigma`（def） | 可測集構成的 σ-代數 | 填入補集、全集、可數聯集封閉性。 |
| `toMeasure`（def） | 外測度限制在 `caraSigma` 上是測度 | 可數可加由 `cara_countable_add` 給出。 |

## 本章值得注意的 Lean 寫法

- **`induction n using Nat.strongRecOn with | _ n ih => …`**：強歸納法。`ih` 的型別是「對所有 `k < n`，結論成立」，比普通歸納的「對 `n − 1` 成立」更強。
- **`let ⟨k, hk, hk'⟩ := mem_finU h; …`**：在 term 模式中拆開存在量詞（相當於 tactic 的 `obtain`）。
- **`rintro ⟨n, hn⟩`**：`intro` 加上立即拆解的合體。
- **`simp only [e] at h` vs `rw [e] at h`**：`rw` 無法改寫 `fun k => …`（λ 抽象）內部含有綁定變數 `k` 的子式，`simp only` 可以。
- **`rwa [h] at this`**：改寫後自動用 `assumption` 關閉目標。
- **`structure` 實例的 `where` 寫法**：`def caraSigma : SigmaAlgebra α where meas := … univ_meas := …`，逐欄位填值；欄位若是函式，可以直接寫參數 `compl_meas _ h := …`。
- **結構遞迴寫的定理**（如 `isCara_finU`、`measure_inter_finU`）：`| 0 => … | n + 1 => …` 中直接呼叫自己即為歸納假設。

## 小結

本章用「部分和有界 + 單調收斂」的關鍵估計，證明 Carathéodory 可測集對可數聯集封閉、外測度在其上可數可加，於是得到 σ-代數 `caraSigma` 與測度 `toMeasure`。第 121 章（`LebesgueMeasure`，`import Minilib.CaraTheorem`）把這套工廠套在勒貝格外測度上，造出 `[0, 1]` 上的勒貝格測度。
