# 第 121 章　LebesgueMeasure：[0, 1] 上的勒貝格測度

> 原始檔：`Minilib/LebesgueMeasure.lean`（約 137 行）　依賴：`IntervalLength`（第 118 章）、`CaraTheorem`（第 120 章）　新增公理：無

## 本章重點

本章把前面幾章的成果組裝起來，正式造出 **`[0, 1]` 上的勒貝格測度（Lebesgue measure）** `lebesgue`：

- 招牌定理 `isCara_Iic`：半直線 `(−∞, c]` 對勒貝格外測度是 Carathéodory 可測的。這是整個建構裡**唯一真正需要動腦的可測性證明**——有了它，所有區間（以及由區間做可數次集合運算得到的集合，也就是 Borel 集）都自動可測。
- `lebesgue` 定義為第 120 章 Carathéodory 定理產生的測度。
- `lebesgue_Ioc`：半開區間 `(p, q]` 的測度是 `q − p`。
- `lebesgue_isProb`：整個實數線的測度是 1——因為本庫的勒貝格外測度只看 `[0, 1]` 內的部分，所以 `lebesgue` 是一個**機率測度**。

這個機率測度後來會被第 123 章（`LebRiemann`）用來比較勒貝格積分與黎曼積分，被第 129 章（`StrongLLN`）當作「在 `[0, 1]` 裡隨機選一點」的機率空間。

## 數學背景

### 從外測度到測度：剩下的工作

回顧路線：

1. 第 116 章：用區間覆蓋定義外測度 `λ*`（只看 `A ∩ [0, 1]`）。
2. 第 118 章：`λ*([p, q]) = q − p`。
3. 第 119、120 章：任何外測度 + Carathéodory ⇒ 可測集的 σ-代數 + 測度。

把 3 套到 1 上，立刻得到一個測度。但若可測集只有空集與全集，這個測度就沒有用。所以必須證明**區間是 Carathéodory 可測的**。由於 σ-代數對補集與差集封閉，只要證明所有半直線 `(−∞, c]` 可測即可：`(p, q] = (−∞, q] \ (−∞, p]`。

### `(−∞, c]` 可測的紙筆證明

記 `H = (−∞, c]`。要證：對任何集合 `t`，

```
λ*(t ∩ H) + λ*(t \ H) ≤ λ*(t)
```

（另一方向是次可加性，自動成立。）

1. 任給 `ε > 0`。由下確界的定義，存在一列開區間 `(aₙ, bₙ)` 覆蓋 `t`（在 `[0, 1]` 中的部分），總長 `S < λ*(t) + ε`。
2. 取一列正數 `wₙ`，總和恰為 `ε`（例如 `ε/2, ε/4, ε/8, …`）。
3. 把每個區間 `(aₙ, bₙ)` 依 `c` 切成兩段：
   - 若整段在 `c` 左邊（`bₙ ≤ c`）：左段 `(aₙ, bₙ)`，右段空的 `(bₙ, bₙ)`；
   - 若整段在 `c` 右邊（`c ≤ aₙ`）：左段空的、右段 `(aₙ, bₙ)`；
   - 若跨過 `c`：左段 `(aₙ, c + wₙ)`、右段 `(c, bₙ)`。

   注意左段要稍微超過 `c`（多 `wₙ`），因為**開區間** `(aₙ, c)` 蓋不到 `c` 本身。代價是總長多了 `wₙ`。
4. 所有左段構成 `t ∩ H` 的覆蓋，總長記為 `S₁`；所有右段構成 `t \ H` 的覆蓋，總長記為 `S₂`。
5. `S₁ + S₂ ≤ ∑ (bₙ − aₙ + wₙ) = S + ε < λ*(t) + 2ε`。
6. 所以 `λ*(t ∩ H) + λ*(t \ H) ≤ S₁ + S₂ < λ*(t) + 2ε`。ε 任意 ⇒ 得證。

### 機率測度

**機率測度（probability measure）** 是全集測度為 1 的測度。因為本庫的覆蓋條件只要求蓋住 `A ∩ [0, 1]`，所以 `λ*(ℝ) = λ*([0, 1]) = 1`。換句話說，`lebesgue` 其實是「`[0, 1]` 上的均勻分布」：`lebesgue(A)` 可以理解成「從 `[0, 1]` 均勻隨機挑一個數，落在 `A` 的機率」。

## 定義與符號

```lean
/-- 半直線 `(−∞, c]`。 -/
def Iic (c : Real) : Set Real := fun x => x ≤ c
```

`Iic` =「Interval, infinite, closed」：左邊無界、右邊閉。

```lean
/-- 半開區間 `(p, q]`。 -/
def Ioc (p q : Real) : Set Real := fun x => p < x ∧ x ≤ q
```

`Ioc` =「Interval, open, closed」：左開右閉。

```lean
/-- **Lebesgue 測度**（定義在 Carathéodory 可測集上）。 -/
noncomputable def lebesgue : FiniteMeasure lebOuterMeasure.caraSigma := lebOuterMeasure.toMeasure
```

- `lebOuterMeasure`（第 116 章）：把勒貝格外測度 `lebOuter` 包裝成 `OuterMeasure Real` 結構。
- `lebOuterMeasure.caraSigma`（第 120 章）：它的 Carathéodory 可測集所成的 σ-代數。
- `lebOuterMeasure.toMeasure`（第 120 章）：限制在可測集上的測度。
- `noncomputable`：`lebOuter` 是用 `Classical.choose` 取下確界定義的，無法實際計算，所以必須標成「不可計算」。
- 型別 `FiniteMeasure lebOuterMeasure.caraSigma` 表示：這是一個定義在 Carathéodory σ-代數上的（實數值）測度。

其他沿用的定義：`Icc`（第 118 章）、`coverSums`、`lebOuter`、`exists_cover_lt`、`exists_pos_weights`（第 116 章）、`IsProb`（第 114 章，`m.μ univ = 1`）。

## 招牌定理精講

### 定理：`Minilib.MeasureTheory.isCara_Iic`

- **Lean 敘述**：

```lean
theorem isCara_Iic (c : Real) : lebOuterMeasure.IsCara (Iic c) := by
```

- **白話翻譯**：對任何實數 `c`，半直線 `(−∞, c]` 對勒貝格外測度是 Carathéodory 可測的。

- **證明思路**：上面「紙筆證明」的六步。本庫用了一個小變形：證明「對所有 `ε > 0`，`λ*(t ∩ H) + λ*(t \ H) ≤ λ*(t) + (ε + ε)`」，再由 `le_of_forall_pos_le2` 推出結論。

- **Lean 證明逐段解說**：

**第一段：歸約與取覆蓋（第 1、2 步）。**

```lean
  apply OuterMeasure.isCara_of_le; intro t
  show lebOuter (t ∩ Iic c) + lebOuter (t \ Iic c) ≤ lebOuter t
  apply le_of_forall_pos_le2; intro ε hε
  obtain ⟨S, ⟨a, b, ⟨hab, hcov⟩, hS⟩, hSlt⟩ := exists_cover_lt t hε
  obtain ⟨w, hw, hwS⟩ := exists_pos_weights hε
```

- `isCara_of_le`（第 119 章）：只需證 `≤` 方向。
- `exists_cover_lt`：取總長 `S < λ*(t) + ε` 的覆蓋 `(a, b)`。
- `exists_pos_weights`：取正數列 `w`，`∑ w = ε`。

**第二段：逐一切開每個區間（第 3 步）。**

```lean
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun n => split_length (a n) (b n) c (w n) (hab n) (hw n)
```

- `split_length`（本章引理）對單一區間做「依 `c` 切成兩段」，用一個型別為 `(Real × Real) × (Real × Real)` 的有序對 `p` 回傳：`p.1 = (左段左端, 左段右端)`、`p.2 = (右段左端, 右段右端)`。
- 選擇公理把「對每個 `n` 都存在切法」變成一個函式 `P : Nat → …`。`hP n` 包含五條性質：兩段長度非負、總長 `≤ (bₙ − aₙ) + wₙ`、左段蓋住 `(aₙ, bₙ)` 中 `≤ c` 的點、右段蓋住 `> c` 的點。

**第三段：處理級數（第 5 步）。**

```lean
  have hbig : HasSum (fun n => (b n - a n) + w n) (S + ε) := by
    have := seq_add hS hwS
    intro δ hδ; obtain ⟨N, hN⟩ := this δ hδ
    exact ⟨N, fun n hn => by rw [partialSum_add]; exact hN n hn⟩
  -- …（省略：hbig0、hsumle）
  obtain ⟨S1, hS1, _⟩ := exists_hasSum_le hl1 (B := S + ε) fun n => le_trans _ _ _
    (partialSum_le_termwise (fun k => by have := hl2 k; grind) n) (hsumle n)
  obtain ⟨S2, hS2, _⟩ := exists_hasSum_le hl2 (B := S + ε) fun n => le_trans _ _ _
    (partialSum_le_termwise (fun k => by have := hl1 k; grind) n) (hsumle n)
  have h12 : S1 + S2 ≤ S + ε := by
    -- …（省略）
```

- `hbig`：`∑ (bₙ − aₙ + wₙ) = S + ε`。`seq_add`（第 17 章）說兩個收斂數列相加，極限相加；`partialSum_add` 說部分和可以拆開。
- `hsumle`（省略部分）：左段長 + 右段長的部分和 `≤ S + ε`。
- `exists_hasSum_le`（本章引理）：非負級數的部分和有界 ⇒ 收斂，且和不超過界。用它得到左段總長 `S1` 與右段總長 `S2` 確實存在（級數收斂）。
- `h12`：`S1 + S2 ≤ S + ε`，用 `lim_le_of_le`。

**第四段：兩組小區間是覆蓋，收尾（第 4、6 步）。**

```lean
  have c1 : S1 ∈ coverSums (t ∩ Iic c) := ⟨fun n => (P n).1.1, fun n => (P n).1.2,
    ⟨fun n => (hP n).1, fun x hx h0 h1 => by
      obtain ⟨n, hn1, hn2⟩ := hcov x hx.1 h0 h1
      exact ⟨n, (hP n).2.2.2.1 x hn1 hn2 hx.2⟩⟩, hS1⟩
  have c2 : S2 ∈ coverSums (t \ Iic c) := …（省略，對稱）
  have := lebOuter_le c1; have := lebOuter_le c2
  grind
```

- `c1`：左段們覆蓋 `t ∩ H`。任取 `x ∈ t ∩ H`，原覆蓋給出 `x ∈ (aₙ, bₙ)`，再用 `hP` 的第四條性質（因為 `x ≤ c`）得到 `x` 在第 `n` 個左段裡。
- `c2`：右段們覆蓋 `t \ H`，同理（`x ∉ H` 即 `c < x`）。
- 由 `lebOuter_le`：`λ*(t ∩ H) ≤ S1`、`λ*(t \ H) ≤ S2`；配合 `S1 + S2 ≤ S + ε` 與 `S < λ*(t) + ε`，`grind` 得到 `≤ λ*(t) + (ε + ε)`。

---

### 定理：`Minilib.MeasureTheory.lebesgue_Ioc`

- **Lean 敘述**：

```lean
theorem lebesgue_Ioc {p q : Real} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : lebesgue.μ (Ioc p q) = q - p := by
```

- **白話翻譯**：對 `0 ≤ p ≤ q ≤ 1`，半開區間 `(p, q]` 的勒貝格測度是 `q − p`。

- **證明思路**：`lebesgue.μ` 定義上就是 `lebOuter`。
  - `≤`：`(p, q] ⊆ [p, q]`，單調性加上 `λ*([p, q]) = q − p`。
  - `≥`：`[p, q] ⊆ (p, q] ∪ [p, p]`，次可加給 `q − p ≤ λ*((p, q]) + λ*([p, p])`，而單點 `[p, p]` 的外測度是 `p − p = 0`。

- **Lean 證明逐段解說**：

```lean
  show lebOuter (Ioc p q) = q - p
  apply le_antisymm
  · have := lebOuter_mono (A := Ioc p q) (B := Icc p q) (fun x h => ⟨le_of_lt h.1, h.2⟩)
    rwa [lebOuter_Icc hp hpq hq] at this
```

- `show` 把 `lebesgue.μ` 展開成 `lebOuter`（定義上相等）。
- `≤` 方向：單調性 + 第 118 章的 `lebOuter_Icc`。

```lean
  · have h1 := lebOuterMeasure.union_le (Ioc p q) (Icc p p)
    have h2 := lebOuter_mono (A := Icc p q) (B := Ioc p q ∪ Icc p p) (fun x h =>
      Classical.byCases (fun hx : p < x => Or.inl ⟨hx, h.2⟩) (fun hx => Or.inr ⟨h.1, by grind⟩))
    have h3 := lebOuter_Icc hp (le_refl p) (le_trans _ _ _ hpq hq)
    show q - p ≤ lebOuter (Ioc p q)
    rw [lebOuter_Icc hp hpq hq] at h2
    have : lebOuterMeasure.μ (Ioc p q ∪ Icc p p) = lebOuter (Ioc p q ∪ Icc p p) := rfl
    -- …（省略：另外兩個 rfl 等式）
    grind
```

- `h1`：次可加 `λ*((p,q] ∪ [p,p]) ≤ λ*((p,q]) + λ*([p,p])`。
- `h2`：`[p, q] ⊆ (p, q] ∪ [p, p]`（分 `p < x` 或 `x = p`），所以 `q − p ≤ λ*((p,q] ∪ [p,p])`。
- `h3`：`λ*([p, p]) = p − p`。
- 三個 `rfl` 等式告訴 `grind`「`lebOuterMeasure.μ` 就是 `lebOuter`」，讓它能把不同寫法的同一個量視為相同，最後線性推理得證。

---

### 定理：`Minilib.MeasureTheory.lebesgue_isProb`

- **Lean 敘述**：

```lean
theorem lebesgue_isProb : lebesgue.IsProb := by
```

- **白話翻譯**：`lebesgue` 是機率測度，即 `lebesgue.μ univ = 1`。

- **證明思路**：覆蓋條件只看 `[0, 1]` 內的點，所以「覆蓋全集」與「覆蓋 `[0, 1]`」是同一件事，`coverSums univ = coverSums [0,1]`，於是 `λ*(ℝ) = λ*([0, 1]) = 1 − 0 = 1`。

- **Lean 證明逐段解說**：

```lean
  show lebOuter univ = 1
  have e : coverSums univ = coverSums (Icc 0 1) := funext fun S => propext
    ⟨fun ⟨a, b, ⟨hab, hc⟩, hS⟩ => ⟨a, b, ⟨hab, fun x _ h0 h1 => hc x (mem_univ x) h0 h1⟩, hS⟩,
     fun ⟨a, b, ⟨hab, hc⟩, hS⟩ => ⟨a, b, ⟨hab, fun x _ h0 h1 => hc x ⟨h0, h1⟩ h0 h1⟩, hS⟩⟩
  have : lebOuter univ = lebOuter (Icc 0 1) := by unfold lebOuter; simp only [e]
  rw [this, lebOuter_Icc (le_refl 0) (le_of_lt zero_lt_one) (le_refl 1)]; grind
```

- `e`：兩個集合（`Set Real` 就是 `Real → Prop`）相等。`funext` 逐點比較，`propext`（命題外延性）把「`↔`」轉成「`=`」。兩個方向都只是把同一個覆蓋重新包裝。
- `unfold lebOuter; simp only [e]`：展開 `lebOuter` 的定義（`Classical.choose (exists_glb (coverSums A) …)`），把 `coverSums univ` 換成 `coverSums (Icc 0 1)`，兩邊就一樣了。
- 最後用 `lebOuter_Icc` 得 `1 − 0`，`grind` 化成 `1`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `split_length` | 把區間 `(a, b)` 依 `c` 切成兩段開區間，總長至多多 `δ`，分別蓋住 `≤ c` 與 `> c` 的點 | 分三種情況（`b ≤ c`、`c ≤ a`、跨過 `c`）直接給出端點，`grind` 檢查不等式。 |
| `le_of_forall_pos_le2` | 若對所有 `ε > 0` 有 `x ≤ y + (ε + ε)`，則 `x ≤ y` | 用第 118 章的 `le_of_forall_pos_le`，代入 `ε/2`。 |
| `exists_hasSum_le` | 非負級數的部分和都 `≤ B` ⇒ 級數收斂到某個 `S ≤ B` | 單調收斂定理 + `lim_le_of_le`。 |
| `isCara_Ioc` | `(p, q]` 是 Carathéodory 可測的 | `(p, q] = (−∞, q] \ (−∞, p]`，用 `isCara_diff`。 |
| `lebesgue`（def） | `[0, 1]` 上的勒貝格測度 | 直接取 `lebOuterMeasure.toMeasure`。 |

## 本章值得注意的 Lean 寫法

- **有序對 `(Real × Real) × (Real × Real)`**：用巢狀的「乘積型別」一次回傳四個數。`p.1.1`、`p.1.2`、`p.2.1`、`p.2.2` 依序取出。
- **長串 `∧` 的存取 `(hP n).2.2.2.1`**：`A ∧ B ∧ C ∧ D ∧ E` 在 Lean 裡是右結合的 `A ∧ (B ∧ (C ∧ (D ∧ E)))`，所以第四項要寫 `.2.2.2.1`、第五項寫 `.2.2.2.2`。
- **`show` 展開定義**：`show lebOuter (Ioc p q) = q - p` 能成功，是因為 `lebesgue.μ` 依定義就是 `lebOuter`；`show` 只要求新目標與舊目標「定義上相等」。
- **`have : X = Y := rfl` 餵給 `grind`**：`grind` 不會自動展開定義，提供這種定義上相等的等式，可以讓它把兩種寫法連起來。
- **`funext` + `propext`**：證明兩個 `Set`（命題值函式）相等的另一種寫法；與 `Set.ext` 效果類似。
- **`unfold lebOuter`**：把定義名稱換成它的定義內容。
- **`noncomputable def`**：定義中用到 `Classical.choose` 等不可計算的東西時必須加上。
- 具名參數 `(A := Ioc p q) (B := Icc p q)` 用來指定隱式參數。

## 小結

本章證明了半直線（因此所有區間）對勒貝格外測度可測，造出 `[0, 1]` 上的勒貝格測度 `lebesgue`，並驗證 `λ((p, q]) = q − p`、`λ(ℝ) = 1`。之後第 123 章（`LebRiemann`）會在這個測度上做積分、與黎曼積分比較；第 129 章（`StrongLLN`）把它當作機率空間，在上面實現硬幣投擲並證明強大數法則。
