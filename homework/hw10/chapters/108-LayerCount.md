# 第 108 章　LayerCount：分層計數恆等式

> 原始檔：`Minilib/LayerCount.lean`（約 144 行）　依賴：`LebesgueInt`（第 106 章）　新增公理：無

## 本章重點

本章只證一個組合恆等式，但它是下一章「積分可加性」的關鍵零件。結論先講：

- 給定 `K` 個可測集 `A₀, …, A_{K−1}`，定義**計數函數** `cnt A K x` = 「點 `x` 落在其中幾個集合裡」。
- 招牌定理 **`layer_count`**：

  ```
  Σ_{k<K} μ(Aₖ) = Σ_{j<K} μ{ x | cnt(x) > j }
  ```

  左邊是「各集合大小的總和」，右邊是「被覆蓋超過 `j` 次的區域」大小的總和。
- 這正是第 106 章「分層蛋糕公式 `∫ f = ∫₀^∞ μ{f > t} dt`」的**離散版**：把 `f = cnt`（一個取整數值的函數），積分 `∫ cnt dμ` 用兩種方式算，答案相同。

## 數學背景

### 用「重複計數」看這個恆等式

想像地上鋪了 `K` 張地毯 `A₀, …, A_{K−1}`，它們可能互相重疊。對地上每一點 `x`，`cnt(x)` 是它上面疊了幾張地毯。

「所有地毯的面積總和」可以兩種方式算：

1. **一張一張算**：`Σₖ μ(Aₖ)`。
2. **一層一層算**：被至少 1 張蓋到的區域 `{cnt > 0}`、至少 2 張 `{cnt > 1}`、……、至少 `K` 張 `{cnt > K−1}`。疊了 `c` 張的點，會被 `{cnt > 0}, …, {cnt > c−1}` 這 `c` 層各算一次，總共算 `c` 次——跟方法 1 一樣。

所以兩者相等。這是「雙重計數」（double counting）的典型例子：用兩種順序數同一個東西。

小例子：數線上 `A₀ = [0, 2]`、`A₁ = [1, 3]`，長度都是 2，總和 4。
- `{cnt > 0} = [0, 3]`，長度 3；`{cnt > 1} = [1, 2]`，長度 1。總和也是 4。

### 為什麼積分可加性需要它

要證 `∫ (f + g) = ∫ f + ∫ g`，困難在於 `{f + g > c}` 跟 `{f > a}`、`{g > b}` 的關係並不簡單。下一章會把 `f`、`g` 的分層和寫成很多個上水平集的測度之和，再用本章的恆等式把「很多集合的測度和」重新排成「覆蓋次數的上水平集」，從而連到 `f + g` 的分層和。這裡先把純組合的部分抽出來證好。

### 歸納證明的想法

對 `K` 歸納。加入第 `K` 張地毯 `A_K` 時：
- 左邊多了 `μ(A_K)`。
- 右邊：一個點的覆蓋次數會超過 `j`，要嘛原本（只用前 `K` 張）就超過 `j`，要嘛原本**剛好是 `j`** 而且它在新地毯 `A_K` 上。也就是

  ```
  {cnt_{K+1} > j} = {cnt_K > j} ⊔ (A_K ∩ {cnt_K = j})      （⊔ 表示不相交聯集）
  ```

  把這式子對 `j = 0, …, K` 加總，第二部分 `Σⱼ μ(A_K ∩ {cnt_K = j})` 恰好是把 `A_K` 依「原本覆蓋次數」分割，加起來就是 `μ(A_K)`；第一部分正是歸納假設的右邊（加上一個空集項 `{cnt_K > K} = ∅`）。

## 定義與符號

```lean
attribute [local instance] Classical.propDecidable

variable {α : Type} {M : SigmaAlgebra α} (m : FiniteMeasure M)

/-- 計數函數。 -/
noncomputable def cnt (A : Nat → Set α) : Nat → α → Nat
  | 0, _ => 0
  | K + 1, x => cnt A K x + (if x ∈ A K then 1 else 0)
```

- `cnt A K x`：`x` 落在 `A 0, …, A (K−1)` 中幾個集合，取值是自然數。
- 遞迴定義：沒有集合時是 0；多看一個集合 `A K` 時，若 `x ∈ A K` 就加 1，否則加 0。
- `if x ∈ A K then 1 else 0` 需要 Lean 能「判斷」`x ∈ A K` 是真是假。一般的命題不能用程式判定，所以本檔開頭加了 `attribute [local instance] Classical.propDecidable`：用古典邏輯宣告「每個命題都可判定」。代價是這個定義不能真的執行，所以標 `noncomputable`。

```lean
/-- `{cnt > j}`。 -/
def gtS (A : Nat → Set α) (K j : Nat) : Set α := fun x => j < cnt A K x

/-- `{cnt = j}`。 -/
def eqS (A : Nat → Set α) (K j : Nat) : Set α := fun x => cnt A K x = j
```

- `gtS A K j`：覆蓋次數 **大於** `j` 的點（"greater than Set"）。
- `eqS A K j`：覆蓋次數 **等於** `j` 的點（"equal Set"）。

## 招牌定理精講

### 定理：`layer_count`

- **Lean 敘述**：

```lean
/-- **分層計數恆等式**。 -/
theorem layer_count {A : Nat → Set α} (hA : ∀ k, M.meas (A k)) :
    ∀ K, partialSum (fun k => m.μ (A k)) K = partialSum (fun j => m.μ (gtS A K j)) K
```

- **白話翻譯**：`m` 是有限測度，`A` 是一列集合，`hA` 說每個 `Aₖ` 都可測。則對每個 `K`，

  `μ(A₀) + ⋯ + μ(A_{K−1}) = μ{cnt_K > 0} + ⋯ + μ{cnt_K > K−1}`。

  （`partialSum u K` 是前 `K` 項和，見第 18 章。）一句話：**各集合測度的總和，等於「被覆蓋超過 j 次」區域的測度沿 j 加總。**

- **證明思路**：對 `K` 歸納。
  1. `K = 0`：兩邊都是空和 0。
  2. `K → K+1`：
     - (a) 對每個 `j`：`μ{cnt_{K+1} > j} = μ{cnt_K > j} + μ(A_K ∩ {cnt_K = j})`（不相交聯集的可加性）。
     - (b) 對 `j < K+1` 加總，右邊拆成兩個和。
     - (c) 第二個和 `Σ_{j<K+1} μ(A_K ∩ {cnt_K = j}) = μ(A_K ∩ {cnt_K < K+1})`（引理 `partition_sum`），而 `cnt_K ≤ K` 永遠成立，所以這就是 `μ(A_K)`。
     - (d) 第一個和的最後一項 `μ{cnt_K > K} = μ(∅) = 0`，其餘用歸納假設換成 `Σ_{k<K} μ(Aₖ)`。
     - (e) 兩邊都是 `Σ_{k<K} μ(Aₖ) + μ(A_K)`。

- **Lean 證明逐段解說**：

```lean
  | 0 => rfl
  | K + 1 => by
    -- `{cnt_{K+1} > j} = {cnt_K > j} ⊔ (A_K ∩ {cnt_K = j})`
    have split : ∀ j, m.μ (gtS A (K + 1) j) = m.μ (gtS A K j) + m.μ (A K ∩ eqS A K j) := fun j => by
      rw [← m.add_disjoint (gtS_meas hA K j) (M.inter_meas (hA K) (eqS_meas hA K j))
        (fun x h1 h2 => by have a : j < cnt A K x := h1; have b : cnt A K x = j := h2.2; omega)]
      congr 1; apply Set.ext; intro x
```

  - 定理用模式匹配寫成結構遞迴：`| 0 => rfl` 處理 `K = 0`（兩邊的 `partialSum _ 0` 定義上都是 0，`rfl` 即可）；`| K + 1 => …` 裡可以呼叫 `layer_count hA K` 當歸納假設。
  - 步驟 (a)：`m.add_disjoint`（第 104 章）說「兩個可測且不相交的集合，聯集測度 = 測度和」。`rw [← …]` 由右往左用，把 `μ s + μ t` 收成 `μ (s ∪ t)`。它需要三個證明：兩個集合可測（`gtS_meas`、`eqS_meas` 與交集可測 `M.inter_meas`），以及不相交（若 `j < cnt` 又 `cnt = j`，`omega` 推出矛盾）。
  - `congr 1`：目標是 `m.μ X = m.μ Y`，`congr 1` 把它化成 `X = Y`。接著 `Set.ext` 逐點比較。

```lean
      show j < cnt A K x + (if x ∈ A K then 1 else 0) ↔ j < cnt A K x ∨ (x ∈ A K ∧ cnt A K x = j)
      by_cases h : x ∈ A K
      · rw [ite_eq_left h]; constructor
        · intro h'; by_cases h2 : j < cnt A K x
          · exact Or.inl h2
          · exact Or.inr ⟨h, by omega⟩
        · rintro (h' | ⟨_, h'⟩) <;> omega
      · rw [ite_eq_right h]; constructor
        · intro h'; exact Or.inl (by omega)
        · rintro (h' | ⟨h', _⟩); · omega
          · exact absurd h' h
```

  - `show` 把集合成員關係攤開成具體的自然數不等式。
  - `by_cases h : x ∈ A K`：分「`x` 在不在新集合裡」兩種情況。`ite_eq_left h`／`ite_eq_right h`（Lean core 的 `if` 化簡引理）把 `if … then 1 else 0` 化成 `1` 或 `0`。
  - 在 `x ∈ A K` 的情況：`j < c + 1` ⇔ `j < c` 或 `c = j`，用 `by_cases` 和 `omega` 處理。
  - 在 `x ∉ A K` 的情況：`j < c + 0` ⇔ `j < c`；右邊第二種情況要求 `x ∈ A K`，與 `h` 矛盾（`absurd h' h`）。
  - `<;> omega`：對前一個策略產生的**每個**子目標都執行 `omega`。

```lean
    have hsplit : partialSum (fun j => m.μ (gtS A (K + 1) j)) (K + 1)
        = partialSum (fun j => m.μ (gtS A K j)) (K + 1) + partialSum (fun j => m.μ (A K ∩ eqS A K j)) (K + 1) := by
      rw [show (fun j => m.μ (gtS A (K + 1) j)) = fun j => m.μ (gtS A K j) + m.μ (A K ∩ eqS A K j) from funext split]
      exact partialSum_add _ _ _
```

  步驟 (b)：`funext split` 把逐點等式變成函式相等，接著 `partialSum_add`（第 18 章：`Σ (u + v) = Σ u + Σ v`）拆成兩個和。

```lean
    rw [hsplit, partition_sum m hA (hA K) K (K + 1)]
    have e1 : A K ∩ (fun x => cnt A K x < K + 1) = A K := Set.ext fun x =>
      ⟨fun h => h.1, fun h => ⟨h, by have := cnt_le A K x; show cnt A K x < K + 1; omega⟩⟩
    have e2 : gtS A K K = ∅ := Set.ext fun x => ⟨fun h => by
      have a : K < cnt A K x := h; have := cnt_le A K x; omega, fun h => absurd h (not_mem_empty x)⟩
```

  步驟 (c)、(d)：
  - `partition_sum`（本章引理，`B = A K`、`J = K + 1`）把第二個和換成 `μ(A_K ∩ {cnt_K < K+1})`。
  - `e1`：因為 `cnt_le` 保證 `cnt_K(x) ≤ K`，條件 `cnt_K < K+1` 永遠成立，所以交集就是 `A_K` 本身。
  - `e2`：`{cnt_K > K}` 是空集，同樣由 `cnt_le` 推出。

```lean
    rw [e1]
    show partialSum (fun k => m.μ (A k)) K + m.μ (A K)
      = (partialSum (fun j => m.μ (gtS A K j)) K + m.μ (gtS A K K)) + m.μ (A K)
    rw [layer_count hA K, e2, m.empty]; grind
```

  步驟 (e)：用 `show` 把兩邊的 `partialSum _ (K+1)` 都攤成「前 `K` 項 + 第 `K` 項」。`layer_count hA K`（歸納假設）把左邊的前 `K` 項換成右邊的形式，`e2` 與 `m.empty`（`μ ∅ = 0`）消掉多出來的那一項，剩下的 `a + b = (a + 0) + b` 交給 `grind`。

### 定理：`partition_sum`

- **Lean 敘述**：

```lean
/-- `Σ_{j<J} μ(B ∩ {cnt = j}) = μ(B ∩ {cnt < J})`。 -/
theorem partition_sum {A : Nat → Set α} (hA : ∀ k, M.meas (A k)) {B : Set α} (hB : M.meas B) (K : Nat) :
    ∀ J, partialSum (fun j => m.μ (B ∩ eqS A K j)) J = m.μ (B ∩ (fun x => cnt A K x < J))
```

- **白話翻譯**：`B` 是可測集。把 `B` 依覆蓋次數 `cnt_K = 0, 1, …, J−1` 切成不相交的幾塊，各塊測度加起來 = `B` 中覆蓋次數 `< J` 那部分的測度。

- **證明思路**：對 `J` 歸納。`J = 0` 時兩邊都是 0（右邊是空集）。`J → J+1` 時，`B ∩ {cnt < J+1} = (B ∩ {cnt < J}) ⊔ (B ∩ {cnt = J})`，兩塊不相交，用可加性。

- **Lean 證明逐段解說**：

```lean
  | 0 => by
    rw [show B ∩ (fun x => cnt A K x < 0) = ∅ from Set.ext fun x => ⟨fun h => absurd h.2 (by show ¬ cnt A K x < 0; omega),
      fun h => absurd h (not_mem_empty x)⟩, m.empty]; rfl
```

  `J = 0`：自然數不可能 `< 0`，所以交集是空集，測度 0；左邊空和也是 0（`rfl`）。

```lean
  | J + 1 => by
    show partialSum (fun j => m.μ (B ∩ eqS A K j)) J + m.μ (B ∩ eqS A K J) = _
    rw [partition_sum hA hB K J]
    have hJ : M.meas (fun x => cnt A K x < J) := by
      -- …（省略：J = 0 時是空集；J = i + 1 時是 compl (gtS A K i)）
    rw [← m.add_disjoint (M.inter_meas hB hJ) (M.inter_meas hB (eqS_meas hA K J))
      (fun x h1 h2 => by have a : cnt A K x < J := h1.2; have b : cnt A K x = J := h2.2; omega)]
    congr 1; apply Set.ext; intro x
    -- …（省略：逐點驗證 (x ∈ B ∧ cnt < J) ∨ (x ∈ B ∧ cnt = J) ↔ x ∈ B ∧ cnt < J + 1）
```

  - 用歸納假設改寫前 `J` 項的和。
  - `hJ`：`{cnt < J}` 可測。`J = i+1` 時它等於 `{cnt > i}` 的補集，用 `▸` 把可測性從一種寫法搬到另一種寫法。
  - 再用 `add_disjoint`（不相交：`cnt < J` 與 `cnt = J` 互斥）合併兩項，最後逐點驗證集合相等，用 `rintro`、`by_cases` 和 `omega`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `cnt_le` | `cnt A K x ≤ K`（`K` 個集合最多覆蓋 `K` 次） | 結構遞迴，`split` 拆開 `if` 後 `omega` |
| `gtS_meas` | 每個 `{cnt_K > j}` 可測 | 對 `K`、`j` 遞迴：`K = 0` 時是空集；`{cnt_{K+1} > 0} = {cnt_K > 0} ∪ A_K`；`{cnt_{K+1} > i+1} = {cnt_K > i+1} ∪ (A_K ∩ {cnt_K > i})`，由聯集、交集可測得證 |
| `eqS_meas` | 每個 `{cnt_K = j}` 可測 | `j = 0`：`{cnt > 0}` 的補集；`j = i+1`：`{cnt > i} \ {cnt > i+1}`（差集可測 `M.diff_meas`） |
| `partition_sum` | 把 `B` 依覆蓋次數切塊，前 `J` 塊測度和 = `μ(B ∩ {cnt < J})` | 對 `J` 歸納 + `add_disjoint`（上面已精講） |

## 本章值得注意的 Lean 寫法

- **雙參數的模式匹配**：`gtS_meas` 寫成
  ```lean
  theorem gtS_meas … : ∀ K j, M.meas (gtS A K j)
    | 0, j => …
    | K + 1, 0 => …
    | K + 1, i + 1 => …
  ```
  同時對 `K` 和 `j` 分情況。第三種情況用到 `gtS_meas hA K (i + 1)` 和 `gtS_meas hA K i`，Lean 會檢查 `K` 變小了，遞迴會終止。
- **`(show X = Y from proof) ▸ h`**：`▸`（讀作 "subst"）用等式 `X = Y` 改寫 `h` 的型別。例如 `M.empty_meas : M.meas ∅`，用 `gtS A 0 j = ∅` 搬過去得到 `M.meas (gtS A 0 j)`。
- **`split <;> omega`**（在 `cnt_le`）：`split` 會把目標中的 `if c then a else b` 分成 `c` 成立與不成立兩個子目標，`<;>` 讓 `omega` 對兩者都執行。
- **`by_cases h : P`**：依「`P` 成立或不成立」分兩支。本檔開頭的 `Classical.propDecidable` 讓任何命題都能這樣分。
- **`first | omega | exact Or.inr h`**：依序嘗試幾種策略，第一個成功的就採用。
- **`rintro (h' | ⟨_, h'⟩)`**：`intro` 一個「或」命題並立刻拆成兩支；第二支再拆開「且」。
- **`congr 1`**：把 `f a = f b` 化成 `a = b`，這裡用來從「測度相等」退到「集合相等」。
- **`absurd h' h`**：從 `h' : P` 和 `h : ¬P` 推出任何東西。

## 小結

本章證明了離散版的分層蛋糕公式 `layer_count`：`K` 個可測集的測度總和，等於「覆蓋次數 > j」的集合測度沿 `j` 加總；核心是一次加入一個集合時的不相交分解 `{cnt_{K+1} > j} = {cnt_K > j} ⊔ (A_K ∩ {cnt_K = j})`。第 109 章（`LebesgueAdd`）同時 `import` 了本章與第 107 章，用這個恆等式完成 Lebesgue 積分的可加性 `∫(f + g) = ∫f + ∫g`。
