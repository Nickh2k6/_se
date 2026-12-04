# 第 27 章　SigmaAlgebra：σ-代數——測度論的第一步

> 原始檔：`Minilib/SigmaAlgebra.lean`（約 98 行）　依賴：`Set`（第 11 章）　新增公理：無

## 本章重點

這一章為「測度論」（measure theory，研究怎麼替集合量「長度、面積、機率」的數學分支）打地基。它定義了兩個東西：以自然數 `ℕ` 編號的**可數聯集** `iUnion` 與**可數交集** `iInter`，以及結構 `SigmaAlgebra α`——一族「可以量大小」的集合。結構本身只要求三條公理（含全集、對補集封閉、對可數聯集封閉），本章接著證明由這三條就能推出：空集可測、兩集合的聯集與交集可測、差集可測、可數交集可測。招牌定理是 `union_meas`（用一個「前面放 `s`、後面全放 `t`」的巧妙數列，把兩集合聯集化成可數聯集）與 `iInter_meas`（用 De Morgan 定律把可數交集轉成可數聯集）。本章結果會在第 104 章（`Measure`）被拿來定義測度。

## 數學背景

### 為什麼需要「可測集」？

我們想替實數線上的集合定義「長度」：區間 `[a, b]` 的長度是 `b − a`，兩個不相交集合的長度相加……。但數學家發現，如果要求「**每一個**集合」都有長度，而且長度滿足平移不變、可數可加，就會產生矛盾（Vitali 集合的例子）。解決方法是：**只替一部分「性質好」的集合定義長度**，這部分集合就叫做**可測集**（measurable set）。

那「一部分」至少要滿足什麼條件，才夠用？直覺上：

1. 全集（整條實數線）應該可以量。
2. 如果 `s` 可以量，那 `s` 的「外面」（補集）也應該可以量。
3. 如果有一串集合 `A₀, A₁, A₂, …` 都可以量，那它們全部聯集起來也應該可以量。

滿足這三條的一族集合就叫做 **σ-代數**（sigma-algebra）。字首「σ」（sigma）在數學裡常表示「可數無限多個」——這裡就是指第 3 條允許**可數無限多個**集合的聯集，而不只是有限個。

### 可數聯集與可數交集

給一串集合 `A₀, A₁, A₂, …`（也就是一個函式 `A : ℕ → Set α`），

- **可數聯集** `⋃ₙ Aₙ`：所有「至少屬於某一個 `Aₙ`」的元素。
- **可數交集** `⋂ₙ Aₙ`：所有「屬於每一個 `Aₙ`」的元素。

例如 `Aₙ = [0, 1 − 1/(n+1)]`，那 `⋃ₙ Aₙ = [0, 1)`；`Bₙ = (−1/(n+1), 1/(n+1))`，那 `⋂ₙ Bₙ = {0}`。

### 從三條公理推出更多性質（紙筆版）

- **空集**：`∅` 是全集的補集，由 1、2 得到。
- **兩集合聯集 `s ∪ t`**：把它看成數列 `s, t, t, t, …` 的可數聯集，由 3 得到。
- **交集 `s ∩ t`**：De Morgan 定律說 `s ∩ t = (sᶜ ∪ tᶜ)ᶜ`（`sᶜ` 表示 `s` 的補集），右邊只用到補集與聯集。
- **差集 `s \ t`**：`s \ t = s ∩ tᶜ`。
- **可數交集**：De Morgan 的可數版本 `⋂ₙ Aₙ = (⋃ₙ Aₙᶜ)ᶜ`。

這正是本章的全部內容，Lean 版本幾乎一步一步照著走。

## 定義與符號

本章沿用第 11 章（`Set`）的集合定義：`Set α` 就是 `α → Prop`（「一個集合」＝「一個判斷元素在不在裡面的命題函式」），`compl s` 是補集、`univ` 是全集、`∅` 是空集，`∪`、`∩`、`\` 分別是聯集、交集、差集。

### 可數聯集與交集

```lean
/-- 可數聯集 `⋃ₙ Aₙ`。 -/
def iUnion (A : Nat → Set α) : Set α := fun a => ∃ n, a ∈ A n

/-- 可數交集 `⋂ₙ Aₙ`。 -/
def iInter (A : Nat → Set α) : Set α := fun a => ∀ n, a ∈ A n
```

- 參數 `A : Nat → Set α` 是「一串集合」：給編號 `n`，回傳第 `n` 個集合 `A n`。
- `iUnion A` 是一個集合，元素 `a` 在裡面的意思是「存在某個 `n` 使得 `a ∈ A n`」。
- `iInter A` 則是「對所有 `n` 都有 `a ∈ A n`」。

名字裡的 `i` 是 indexed（有編號的）的意思。配套的三個小引理：

```lean
theorem mem_iUnion {A : Nat → Set α} {a : α} : a ∈ iUnion A ↔ ∃ n, a ∈ A n := Iff.rfl

theorem mem_iInter {A : Nat → Set α} {a : α} : a ∈ iInter A ↔ ∀ n, a ∈ A n := Iff.rfl

theorem subset_iUnion (A : Nat → Set α) (n : Nat) : A n ⊆ iUnion A := fun _ h => ⟨n, h⟩
```

前兩個只是「把定義攤開」，證明是 `Iff.rfl`（兩邊按定義本來就一樣，所以「若且唯若」直接成立）。`subset_iUnion` 說每個 `A n` 都包含在聯集裡：若 `a ∈ A n`，那見證 `⟨n, h⟩` 就證明了 `∃ n, a ∈ A n`。

### σ-代數結構

```lean
/-- **σ-代數**。 -/
structure SigmaAlgebra (α : Type) where
  /-- 可測集。 -/
  meas : Set α → Prop
  univ_meas : meas univ
  compl_meas : ∀ s, meas s → meas (compl s)
  iUnion_meas : ∀ A : Nat → Set α, (∀ n, meas (A n)) → meas (iUnion A)
```

`structure`（結構）就像 Python 的資料類別：把幾個欄位綁在一起。這裡的四個欄位：

| 欄位 | 型別 | 意思 |
|---|---|---|
| `meas` | `Set α → Prop` | 判斷一個集合「是否可測」的命題。`M.meas s` 讀作「`s` 在 `M` 中可測」。 |
| `univ_meas` | `meas univ` | 公理 1：全集可測。 |
| `compl_meas` | `∀ s, meas s → meas (compl s)` | 公理 2：可測集的補集可測。 |
| `iUnion_meas` | `∀ A, (∀ n, meas (A n)) → meas (iUnion A)` | 公理 3：一串可測集的可數聯集可測。 |

注意：後三個欄位的型別是**命題**，所以它們的值是**證明**。要建構一個 `SigmaAlgebra`，你不只要給出 `meas`，還要附上三條公理的證明——這是 Lean 把「數學結構＋公理」打包的標準手法。

### 最大的 σ-代數

```lean
/-- 最大的 σ-代數：所有集合都可測。 -/
def SigmaAlgebra.top (α : Type) : SigmaAlgebra α where
  meas _ := True
  univ_meas := trivial
  compl_meas _ _ := trivial
  iUnion_meas _ _ := trivial
```

這是一個具體例子：令「每個集合都可測」（`meas _ := True`）。三條公理都變成「證明 `True`」，用 `trivial` 即可。它說明 `SigmaAlgebra` 這個結構確實「有東西」，不是空的。（在實數上，這個 σ-代數太大，無法配上合理的長度；但作為抽象結構它完全合法。）

## 招牌定理精講

### 定理：`Minilib.MeasureTheory.SigmaAlgebra.union_meas`

- **Lean 敘述**：

```lean
theorem union_meas {s t : Set α} (hs : M.meas s) (ht : M.meas t) : M.meas (s ∪ t) := by
```

- **白話翻譯**：`M` 是一個 σ-代數（在 `variable (M : SigmaAlgebra α)` 宣告，見下方「值得注意的寫法」）。`s`、`t` 是兩個集合；`hs` 是「`s` 可測」的證明、`ht` 是「`t` 可測」的證明。結論：**兩個可測集的聯集 `s ∪ t` 也可測。**

- **證明思路**：σ-代數的公理只講「可數無限多個」的聯集，沒有直接講「兩個」。技巧是造一串集合
  `A₀ = s, A₁ = t, A₂ = t, A₃ = t, …`
  每個 `Aₙ` 都可測，所以 `⋃ₙ Aₙ` 可測；而這串的聯集剛好就是 `s ∪ t`（重複聯集 `t` 不會多出東西）。

- **Lean 證明逐段解說**：

第一段：套用公理 3。

```lean
  have h := M.iUnion_meas (fun n => if n = 0 then s else t) (fun n => by by_cases e : n = 0 <;> simp [e, hs, ht])
```

- `fun n => if n = 0 then s else t` 就是上面那串集合：`n = 0` 時給 `s`，否則給 `t`。
- 第二個參數要證明「每個 `A n` 都可測」。對任意 `n`，用 `by_cases e : n = 0` 分兩種情況（`n = 0` 或不是），`<;>` 表示「對產生的每個子目標都執行後面的指令」，`simp [e, hs, ht]` 把 `if` 化簡掉後，用 `hs` 或 `ht` 收尾。
- 得到的 `h` 是：`M.meas (iUnion (fun n => if n = 0 then s else t))`。

第二段：證明這個可數聯集就等於 `s ∪ t`。

```lean
  have e : iUnion (fun n => if n = 0 then s else t) = s ∪ t := Set.ext fun a => by
    constructor
    · rintro ⟨n, hn⟩
      by_cases e : n = 0
      · simp only [e, ite_true] at hn; exact Or.inl hn
      · simp only [e, ite_false] at hn; exact Or.inr hn
    · rintro (h | h)
      · exact ⟨0, by simp only [ite_true]; exact h⟩
      · exact ⟨1, by simp only [show (1 : Nat) ≠ 0 by decide, ite_false]; exact h⟩
```

- `Set.ext`（集合外延性，第 11 章）：兩個集合相等，只要證明「對每個 `a`，`a` 在左邊 ↔ `a` 在右邊」。
- `constructor` 把 `↔` 拆成兩個方向。
- **「⊆」方向**：`rintro ⟨n, hn⟩` 把「存在 `n` 使 `a ∈ A n`」拆成 `n` 和 `hn`。再看 `n = 0`：是的話 `hn : a ∈ s`，用 `Or.inl` 放進聯集左半；不是的話 `hn : a ∈ t`，用 `Or.inr` 放進右半。`ite_true`／`ite_false` 是把 `if True then x else y` 化成 `x`（或 `y`）的改寫規則。
- **「⊇」方向**：`rintro (h | h)` 把 `a ∈ s ∨ a ∈ t` 拆成兩種情況。若 `a ∈ s`，取編號 `0`；若 `a ∈ t`，取編號 `1`（並用 `decide` 算出 `1 ≠ 0`）。

第三段：把 `h` 裡的可數聯集換成 `s ∪ t`。

```lean
  rwa [e] at h
```

`rwa` 是「`rw` 之後再 `assumption`」：先用等式 `e` 改寫 `h`，改完後 `h` 恰好就是目標，自動收尾。

### 定理：`Minilib.MeasureTheory.SigmaAlgebra.iInter_meas`

- **Lean 敘述**：

```lean
theorem iInter_meas (A : Nat → Set α) (hA : ∀ n, M.meas (A n)) : M.meas (iInter A) := by
```

- **白話翻譯**：`A` 是一串集合，`hA` 說每一個 `A n` 都可測。結論：**可數交集 `⋂ₙ Aₙ` 可測。**

- **證明思路**：可數版 De Morgan 定律：
  `⋂ₙ Aₙ = (⋃ₙ Aₙᶜ)ᶜ`。
  直觀上：「`a` 屬於每一個 `Aₙ`」等於「不存在任何 `n` 使 `a` 不屬於 `Aₙ`」。右邊只用到補集和可數聯集，三條公理就夠了：先對每個 `Aₙ` 取補（公理 2），再聯集（公理 3），再取補（公理 2）。

- **Lean 證明逐段解說**：

```lean
  have h := M.compl_meas _ (M.iUnion_meas (fun n => compl (A n)) (fun n => M.compl_meas _ (hA n)))
```

由內而外讀：`M.compl_meas _ (hA n)` 證明「`A n` 的補集可測」；`M.iUnion_meas` 用它證明「這些補集的可數聯集可測」；最外面的 `M.compl_meas` 再證明「整個聯集的補集可測」。底線 `_` 讓 Lean 自己推算該填哪個集合。

```lean
  have e : compl (iUnion fun n => compl (A n)) = iInter A := Set.ext fun a =>
    ⟨fun h n => Classical.byContradiction fun h' => h ⟨n, h'⟩, fun h ⟨n, hn⟩ => hn (h n)⟩
```

這是 De Morgan 定律本身，以「證明項」（直接寫出證明的函式，而不用 tactic）的寫法完成：

- **左 ⇒ 右**：已知 `h`：「`a` 不在任何 `compl (A n)` 的聯集裡」。要證對每個 `n`，`a ∈ A n`。用反證法 `Classical.byContradiction`：假設 `h' : a ∉ A n`，那 `⟨n, h'⟩` 就證明了 `a` 在那個聯集裡，與 `h` 矛盾。
- **右 ⇒ 左**：已知 `h`：「對所有 `n`，`a ∈ A n`」。要證 `a` 不在聯集裡，也就是假設 `⟨n, hn⟩`（某個 `n` 使 `a ∉ A n`）推出矛盾：`hn (h n)` 正是「`a ∈ A n` 且 `a ∉ A n`」的矛盾。

```lean
  rwa [e] at h
```

和前一個定理一樣，用等式改寫後收尾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `mem_iUnion`、`mem_iInter` | `a ∈ ⋃ₙ Aₙ ↔ ∃ n, a ∈ Aₙ`；`a ∈ ⋂ₙ Aₙ ↔ ∀ n, a ∈ Aₙ` | 按定義成立，`Iff.rfl`。 |
| `subset_iUnion` | 每個 `Aₙ ⊆ ⋃ₙ Aₙ` | 直接給見證 `⟨n, h⟩`。 |
| `SigmaAlgebra.empty_meas` | 空集可測 | `univ` 的補集可測，再證 `compl univ = ∅`，用 `rwa` 改寫。 |
| `SigmaAlgebra.compl_compl_eq` | 補集的補集等於自己：`(sᶜ)ᶜ = s` | `Set.ext`，一個方向用反證法 `Classical.byContradiction`。 |
| `SigmaAlgebra.inter_meas` | 兩個可測集的交集可測 | `s ∩ t = (sᶜ ∪ tᶜ)ᶜ`（De Morgan），套用 `compl_meas` 與 `union_meas`。 |
| `SigmaAlgebra.diff_meas` | 兩個可測集的差集 `s \ t` 可測 | `s \ t` 按定義就是 `s ∩ tᶜ`（`rfl`），套用 `inter_meas`。 |
| `SigmaAlgebra.top` | 「所有集合都可測」構成一個 σ-代數 | 三條公理都化為 `True`，用 `trivial`。 |

## 本章值得注意的 Lean 寫法

- **`variable (M : SigmaAlgebra α)` 與 `M.meas`、`M.union_meas`**：在 `namespace SigmaAlgebra` 裡宣告 `variable (M : …)` 後，其後每個定理都自動多一個參數 `M`。因為這些定理放在 `SigmaAlgebra` 命名空間下，可以用「點記法」呼叫：`M.union_meas hs ht` 就是 `SigmaAlgebra.union_meas M hs ht`。同理 `M.meas` 是取出結構的欄位。
- **用 `if … then … else` 造數列**：`fun n => if n = 0 then s else t`。配合 `by_cases` 與 `simp [ite_true]`／`ite_false` 處理分支。
- **`<;>`**：`by_cases e : n = 0 <;> simp [e, hs, ht]` 讓 `simp` 同時作用在兩個分支上，省得寫兩次。
- **`rintro` 的模式**：`rintro ⟨n, hn⟩` 拆開 `∃`；`rintro (h | h)` 拆開 `∨` 成兩個情況。
- **`rwa [e] at h`**：先改寫再 `assumption`。本章每個定理都是同一個套路——「先用公理得到某個複雜集合可測（`h`），再證明那個複雜集合等於目標集合（`e`），最後 `rwa`」。
- **`Classical.byContradiction`**：Lean core 提供的反證法：要證 `p`，只要從 `¬p` 推出矛盾。它屬於古典邏輯（第 2 章的排中律也是這類）。
- **`show (1 : Nat) ≠ 0 by decide`**：就地產生一個小事實的證明丟給 `simp` 用；`decide` 直接計算判定。
- **`structure … where` 建構實例**：`SigmaAlgebra.top` 用 `where` 逐欄位填值，`meas _ := True` 中的 `_` 表示「不管參數是什麼」。

## 小結

本章用三條公理定義了 σ-代數，並證明可測集對空集、有限聯集、交集、差集、可數交集都封閉——所有推論都只靠「補集＋可數聯集」與 De Morgan 定律。這套「先證複雜集合可測，再證它等於目標」的手法很典型。第 104 章（`Measure`）會 `import Minilib.SigmaAlgebra`，在 σ-代數上定義測度（替可測集指定「大小」並要求可數可加）。
