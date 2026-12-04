# 第 29 章　SetTheory：不動點、Schröder–Bernstein 與可數性

> 原始檔：`Minilib/SetTheory.lean`（約 263 行）　依賴：`Function`（第 28 章）　新增公理：無（用到第 2 章的排中律與 Lean 內建的選擇公理 `Classical.choose`）

## 本章重點

這一章收集了集合論的三個經典結果。第一，**Knaster–Tarski 不動點定理**（`lfp_fixed`）：任何「單調」的集合映射都有最小不動點，而且可以明確寫成「所有前不動點的交集」。第二，**Schröder–Bernstein 定理**（`schroeder_bernstein`）：如果 `α` 可以單射進 `β`、`β` 也可以單射進 `α`，那 `α` 和 `β` 之間就有雙射——它的證明正是拿 Knaster–Tarski 造出關鍵集合。第三，一系列**可數性**結果：Cantor 配對函式讓 `ℕ × ℕ` 與 `ℕ` 一一對應（`pair_bijective`）、`ℤ` 與 `ℕ` 一一對應（`zigzag_bijective`）、可數個可數集的聯集仍可數（`countable_iUnion`），以及 `ℕ` 的子集全體不可數（`not_countable_set_nat`，由上一章的 Cantor 定理推出）。

## 數學背景

### 「比較無限集合的大小」

兩個有限集合，數一數元素個數就能比大小。無限集合不能數，但可以用函式來比：

- 有一個 `α → β` 的**單射**，代表「`α` 不比 `β` 大」（`α` 的元素可以各自找到 `β` 中不同的位置）。
- 有一個 `α → β` 的**雙射**，代表「`α` 和 `β` 一樣大」。

自然的問題：如果 `α` 不比 `β` 大、`β` 也不比 `α` 大，它們是否一樣大？答案是肯定的，這就是 **Schröder–Bernstein 定理**。它聽起來顯然，但其實不簡單：手上兩個單射 `f : α → β`、`g : β → α` 本身通常都不是雙射，要「拼」出一個雙射。

### 不動點與 Knaster–Tarski

**不動點**（fixed point）：若 `F(S) = S`，則 `S` 是 `F` 的不動點。這裡 `F` 是「把集合送到集合」的映射 `Set α → Set α`。

**單調**（monotone）：`S ⊆ T` 就有 `F(S) ⊆ F(T)`。

**Knaster–Tarski 定理**（集合版）：單調的 `F` 一定有不動點，而且有「最小的」一個，寫法是
`lfp F = ⋂ { S | F(S) ⊆ S }`
（lfp 是 least fixed point，最小不動點；滿足 `F(S) ⊆ S` 的 `S` 叫「前不動點」）。紙筆證明：

1. 令 `L` 是所有前不動點的交集。對任何前不動點 `S`，`L ⊆ S`，單調得 `F(L) ⊆ F(S) ⊆ S`。所以 `F(L)` 包含於每個前不動點，也就包含於它們的交集：`F(L) ⊆ L`。
2. 由 1 和單調，`F(F(L)) ⊆ F(L)`，所以 `F(L)` 也是前不動點，於是 `L ⊆ F(L)`。
3. 兩邊包含，得 `F(L) = L`。

### Schröder–Bernstein 的證明想法

給兩個單射 `f : α → β`、`g : β → α`。我們想把 `α` 切成兩塊 `S` 與 `Sᶜ`（`Sᶜ` 是補集）：

- 在 `S` 上用 `f` 送過去；
- 在 `Sᶜ` 上用 `g` 的「反方向」送回去（`g` 是單射，所以在它的值域上可以反過來）。

要讓這樣拼出來的函式剛好是雙射，`S` 需要滿足：「`Sᶜ` 恰好等於 `g` 把『`β` 中沒被 `f(S)` 用掉的部分』送過來的結果」，也就是
`Sᶜ = g( (f(S))ᶜ )`，等價於 `S = ( g( (f(S))ᶜ ) )ᶜ`。
右邊看成 `S` 的函式 `F(S)`，它是單調的（取兩次補集、兩次像，方向翻兩次回到原方向），所以 Knaster–Tarski 給我們一個 `S = F(S)`。

### 可數性與 Cantor 配對

**可數**（countable）：可以單射進自然數 `ℕ`，也就是可以把元素「編號」（不同元素不同號碼）。

**Cantor 配對**：把 `ℕ × ℕ` 排成一個平面格子，沿著斜對角線依序編號：

```
(0,0)→0
(1,0)→1  (0,1)→2
(2,0)→3  (1,1)→4  (0,2)→5
(3,0)→6  ...
```

第 `d` 條對角線是 `a + b = d` 的點，它之前共有 `0 + 1 + ⋯ + d = T(d)` 個點（`T` 是**三角數**），所以 `(a, b)` 的編號是 `T(a + b) + b`。

**ℤ 的之字形編號**：`0, −1, 1, −2, 2, …` 依序對應 `0, 1, 2, 3, 4, …`。

**`Set ℕ` 不可數**：上一章的 Cantor 定理說 `ℕ → Set ℕ` 不可能滿射；如果 `Set ℕ` 能單射進 `ℕ`，就能反過來做出一個滿射，矛盾。

## 定義與符號

### Knaster–Tarski 部分

```lean
/-- `F` 單調：`s ⊆ t ⇒ F s ⊆ F t`。 -/
def Monotone (F : Set α → Set α) : Prop := ∀ s t, s ⊆ t → F s ⊆ F t

/-- 最小不動點：所有滿足 `F s ⊆ s` 的集合之交。 -/
def lfp (F : Set α → Set α) : Set α := fun a => ∀ s, F s ⊆ s → a ∈ s
```

- `Monotone F`：單調性，就是上面的數學定義。
- `lfp F`：元素 `a` 屬於它，若且唯若「對每個前不動點 `s`（滿足 `F s ⊆ s`），`a ∈ s`」——這正是「所有前不動點的交集」，只是不需要先建一個「集合的集合」，直接寫成謂詞。

### Schröder–Bernstein 用的映射

```lean
/-- Schröder–Bernstein 用的單調映射 `F(S) = (g((f S)ᶜ))ᶜ`。 -/
def sbMap (f : α → β) (g : β → α) (S : Set α) : Set α :=
  Set.compl (Set.image g (Set.compl (Set.image f S)))
```

由內而外：`Set.image f S` 是 `f(S)`；取補集得 `(f(S))ᶜ`；用 `g` 送回去得 `g((f(S))ᶜ)`；再取補集。

### 可數性部分

```lean
/-- 可數：存在到 `ℕ` 的單射。 -/
def Countable (α : Type u) : Prop := ∃ f : α → Nat, Function.Injective f

/-- 三角數 `T d = 0 + 1 + ⋯ + d`（遞迴定義，免除法）。 -/
def tri : Nat → Nat
  | 0 => 0
  | d + 1 => tri d + (d + 1)

/-- **Cantor 配對**：`(a, b) ↦ T(a + b) + b`（沿對角線編號）。 -/
def pair (x : Nat × Nat) : Nat := tri (x.1 + x.2) + x.2

/-- 配對的逆：沿對角線走 `n` 步。 -/
def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    match unpair n with
    | (0, b) => (b + 1, 0)
    | (a + 1, b) => (a, b + 1)
```

- `Countable α`：型別 `α` 可數。
- `tri`：三角數。用遞迴寫（`T(d+1) = T(d) + (d+1)`），避免公式 `d(d+1)/2` 裡的除法（自然數除法在 Lean 中會無條件捨去，處理起來比較麻煩）。
- `pair`：`x.1`、`x.2` 是有序對的第一、第二個分量。
- `unpair`：「從 `(0,0)` 開始沿對角線走 `n` 步」。在對角線上的走法是 `(a+1, b) → (a, b+1)`（往左上走一格）；走到盡頭 `(0, b)` 就跳到下一條對角線的開頭 `(b+1, 0)`。`match unpair n with` 是依上一步的結果分情況。

```lean
/-- `ℤ → ℕ` 的「之字形」編號：`0, −1, 1, −2, 2, …` ↦ `0, 1, 2, 3, 4, …`。 -/
def zigzag : Int → Nat
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1
```

Lean 的整數 `Int` 有兩種「建構子」（constructor，產生值的方式）：`Int.ofNat n` 代表非負整數 `n`，`Int.negSucc n` 代表負整數 `−(n+1)`。所以非負數送到偶數、負數送到奇數。

```lean
/-- 集合 `s` 可數：在 `s` 上有到 `ℕ` 的單射。 -/
def CountableSet {α : Type u} (s : Set α) : Prop :=
  ∃ f : α → Nat, ∀ x y, x ∈ s → y ∈ s → f x = f y → x = y
```

`CountableSet s` 是「子集版」的可數：`f` 定義在整個 `α` 上，但只要求在 `s` 裡面是單射。

## 招牌定理精講

### 定理：`Minilib.SetTheory.lfp_fixed`（Knaster–Tarski）

- **Lean 敘述**：

```lean
theorem lfp_fixed {F : Set α → Set α} (hF : Monotone F) : F (lfp F) = lfp F := by
```

- **白話翻譯**：`F` 是把 `α` 的子集送到子集的映射，`hF` 說它單調。結論：**`lfp F` 是 `F` 的不動點**，也就是 `F(lfp F) = lfp F`。

- **證明思路**：就是「數學背景」裡的三步：先證 `F(L) ⊆ L`，再證 `L ⊆ F(L)`，最後兩邊包含得相等。

- **Lean 證明逐段解說**：先看兩個輔助引理。

```lean
theorem lfp_le {F : Set α → Set α} {s : Set α} (h : F s ⊆ s) : lfp F ⊆ s :=
  fun _ ha => ha s h
```

`lfp_le`：`lfp F` 包含於任何前不動點 `s`。因為 `a ∈ lfp F` 的定義就是「對每個前不動點 `s`，`a ∈ s`」，直接把 `s` 和 `h` 餵進去（`ha s h`）即可。

```lean
theorem lfp_prefixed {F : Set α → Set α} (hF : Monotone F) : F (lfp F) ⊆ lfp F :=
  fun _ ha s hs => hs (hF (lfp F) s (lfp_le hs) ha)
```

`lfp_prefixed`：步驟 1，`F(L) ⊆ L`。取 `a ∈ F(L)`（`ha`），要證 `a ∈ lfp F`，也就是對任意前不動點 `s`（`hs : F s ⊆ s`）證 `a ∈ s`。`lfp_le hs : L ⊆ s`，單調 `hF` 得 `F(L) ⊆ F(s)`，所以 `a ∈ F s`，再由 `hs` 得 `a ∈ s`。

主定理：

```lean
  apply Set.subset_antisymm (lfp_prefixed hF)
  exact lfp_le (hF _ _ (lfp_prefixed hF))
```

- `Set.subset_antisymm`（第 11 章）：`s ⊆ t` 且 `t ⊆ s` ⇒ `s = t`。先填入第一個包含 `lfp_prefixed hF`，剩下要證 `lfp F ⊆ F (lfp F)`。
- 步驟 2：`hF _ _ (lfp_prefixed hF)` 是「對 `F(L) ⊆ L` 兩邊套 `F`」，得 `F(F(L)) ⊆ F(L)`，表示 `F(L)` 是前不動點；`lfp_le` 就給出 `L ⊆ F(L)`。

順帶一提，`lfp_least` 證明「任何不動點 `s` 都包含 `lfp F`」，所以它確實是**最小**的不動點。

### 定理：`Minilib.SetTheory.schroeder_bernstein`

- **Lean 敘述**：

```lean
theorem schroeder_bernstein {f : α → β} {g : β → α} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ h : α → β, Fn.Bijective h := by
```

- **白話翻譯**：`f : α → β` 是單射（`hf`），`g : β → α` 也是單射（`hg`）。結論：**存在一個雙射 `h : α → β`**。

- **證明思路**：
  1. 令 `S = lfp(sbMap f g)`，由 Knaster–Tarski，`S = (g((f(S))ᶜ))ᶜ`，也就是 `Sᶜ = g((f(S))ᶜ)`。
  2. 所以每個 `a ∉ S` 都可以寫成 `a = g b`，其中 `b ∉ f(S)`。
  3. 定義 `h(a) = f(a)`（若 `a ∈ S`），否則 `h(a) = ` 那個 `b`。
  4. 單射：分四種情況（`a, a'` 各自在不在 `S`）。兩個都在 `S`：`f` 單射。一個在一個不在：`f(a) ∈ f(S)`，但另一個的值 `b ∉ f(S)`，不可能相等。兩個都不在：`a = g(b) = g(b') = a'`。
  5. 滿射：給 `b ∈ β`。若 `b ∈ f(S)`，`b = f(a)` 且 `a ∈ S`。否則 `g(b) ∈ g((f(S))ᶜ) = Sᶜ`，`h(g b)` 是某個 `b'` 使 `g(b') = g(b)`，由 `g` 單射得 `b' = b`。

- **Lean 證明逐段解說**：

第一段：取不動點，並證明步驟 2。

```lean
  let S := lfp (sbMap f g)
  have hS : sbMap f g S = S := lfp_fixed (sbMap_mono f g)
  -- `a ∉ S` ⇒ `a = g b`，其中 `b ∉ f(S)`
  have hout : ∀ a, ¬ a ∈ S → ∃ b, ¬ b ∈ Set.image f S ∧ g b = a := fun a ha => by
    refine by_contra fun hno => ha ?_
    rw [← hS]
    intro ⟨b, hb, hba⟩
    exact hno ⟨b, hb, hba⟩
```

- `sbMap_mono` 證明 `sbMap f g` 單調（由「補集反序」`compl_subset_compl` 與「像保持包含」`Set.image_mono` 組合，翻兩次方向）。
- `hout` 用反證法 `by_contra`（第 2 章 `Logic` 的定理）：假設 `hno`：「不存在這樣的 `b`」，要推出 `a ∈ S` 以和 `ha : a ∉ S` 矛盾。`?_` 是「留一個洞待會再填」，這個洞的目標是 `a ∈ S`。
- `rw [← hS]` 把目標的 `S` 換成 `sbMap f g S`，也就是 `a ∉ g((f(S))ᶜ)`。這是否定，所以 `intro ⟨b, hb, hba⟩` 假設 `a` 在那個像裡（`b ∉ f(S)` 且 `g b = a`），立刻和 `hno` 矛盾。

第二段：定義 `h`（程式碼裡叫 `ginv`）並記下它在兩種情況的值。

```lean
  let ginv : α → β := fun a => if h : a ∈ S then f a else Classical.choose (hout a h)
  have hginv_out : ∀ a (h : ¬ a ∈ S), ginv a = Classical.choose (hout a h) := fun a h => by
    show (if h' : a ∈ S then f a else _) = _
    split
    · next h' => exact absurd h' h
    · rfl
  have hginv_in : ∀ a, a ∈ S → ginv a = f a := fun a h => by
    -- …（與上面對稱，省略）
```

- `if h : a ∈ S then … else …` 是「依賴型 if」：在 `else` 分支裡可以使用 `h : ¬ a ∈ S`，所以能呼叫 `hout a h`。`Classical.choose` 從存在敘述中挑出那個 `b`。
- 能對任意命題 `a ∈ S` 寫 `if`，是因為這一節開頭有 `attribute [local instance] Classical.propDecidable`（讓每個命題都「可判定」，見下方「值得注意的寫法」）。
- `hginv_out`／`hginv_in` 用 `split` 把 `if` 拆成兩個分支：符合的那一支用 `rfl`，不符合的那一支假設互相矛盾，用 `absurd` 收掉。

第三段：單射，四種情況。

```lean
  refine ⟨ginv, fun a a' heq => ?_, fun b => ?_⟩
  · -- 單射
    by_cases ha : a ∈ S <;> by_cases ha' : a' ∈ S
    · rw [hginv_in a ha, hginv_in a' ha'] at heq; exact hf heq
    · exfalso
      rw [hginv_in a ha, hginv_out a' ha'] at heq
      exact (Classical.choose_spec (hout a' ha')).left (heq ▸ ⟨a, ha, rfl⟩)
    -- …（第三種情況與第二種對稱，省略）
    · rw [hginv_out a ha, hginv_out a' ha'] at heq
      rw [← (Classical.choose_spec (hout a ha)).right, ← (Classical.choose_spec (hout a' ha')).right,
        heq]
```

- `refine ⟨ginv, ?_, ?_⟩`：宣布雙射就是 `ginv`，留下單射、滿射兩個洞。
- `by_cases ha : a ∈ S <;> by_cases ha' : a' ∈ S` 一次產生 4 個情況。
- 情況「都在 `S`」：`heq` 改寫成 `f a = f a'`，用 `hf`。
- 情況「`a ∈ S`、`a' ∉ S`」：`exfalso` 表示「改證 `False`」。`heq : f a = b'`（`b'` 是挑出來的元素）。`⟨a, ha, rfl⟩` 證明 `f a ∈ f(S)`，`heq ▸` 把它轉成 `b' ∈ f(S)`；但 `choose_spec … .left` 說 `b' ∉ f(S)`，矛盾。
- 情況「都不在 `S`」：`heq : b = b'`。`choose_spec … .right` 是 `g b = a` 與 `g b' = a'`，把目標 `a = a'` 反向改寫成 `g b = g b'`，再用 `heq` 改寫就成立。

第四段：滿射。

```lean
  · -- 滿射
    by_cases hb : b ∈ Set.image f S
    · obtain ⟨a, ha, hab⟩ := hb
      exact ⟨a, by rw [hginv_in a ha, hab]⟩
    · have hgb : ¬ g b ∈ S := by
        rw [← hS]
        intro hc
        exact hc ⟨b, hb, rfl⟩
      refine ⟨g b, ?_⟩
      rw [hginv_out (g b) hgb]
      exact hg (Classical.choose_spec (hout (g b) hgb)).right
```

- 若 `b ∈ f(S)`：拆出 `a ∈ S`、`f a = b`，原像就是 `a`。
- 否則先證 `g b ∉ S`：把 `S` 換成 `sbMap f g S`，假設 `hc : g b ∈ (g((f S)ᶜ))ᶜ`，而 `⟨b, hb, rfl⟩` 恰好證明 `g b ∈ g((f S)ᶜ)`，矛盾。
- 原像取 `g b`。`ginv (g b)` 是挑出的 `b'`，滿足 `g b' = g b`，由 `g` 單射 `hg` 得 `b' = b`。

### 定理：`Minilib.SetTheory.countable_iUnion`

- **Lean 敘述**：

```lean
open scoped Classical in
/-- **可數個可數集的併仍可數**（用選擇公理挑出每個集合的單射與每點所屬的集合）。 -/
theorem countable_iUnion {α : Type u} (S : Nat → Set α) (h : ∀ i, CountableSet (S i)) :
    CountableSet (fun x => ∃ i, x ∈ S i) := by
```

- **白話翻譯**：`S 0, S 1, S 2, …` 是一串 `α` 的子集，`h` 說每一個 `S i` 都可數。結論：**它們的聯集 `{x | ∃ i, x ∈ S i}` 也可數。**

- **證明思路**：對每個 `i` 挑一個 `S i` 上的單射 `fᵢ : α → ℕ`；對聯集中的每個 `x` 挑一個它所屬的編號 `idx(x)`。然後把 `x` 編成兩個數 `(idx(x), f_{idx(x)}(x))`，再用 Cantor 配對壓成一個自然數。如果兩個點 `x, y` 得到相同編號，配對單射告訴我們 `idx(x) = idx(y) = i` 而且 `fᵢ(x) = fᵢ(y)`，兩點又都在 `S i` 裡，所以 `x = y`。

- **Lean 證明逐段解說**：

```lean
  let f := fun i => Classical.choose (h i)
  have hf := fun i => Classical.choose_spec (h i)
  let idx := fun x => if hx : ∃ i, x ∈ S i then Classical.choose hx else 0
  have hidx : ∀ x (hx : ∃ i, x ∈ S i), x ∈ S (idx x) := fun x hx => by
    show x ∈ S (if hx : ∃ i, x ∈ S i then Classical.choose hx else 0)
    simp only [hx, ↓reduceDIte]; exact Classical.choose_spec hx
```

- `f i`：從 `h i : CountableSet (S i)` 挑出的單射；`hf i` 是它「在 `S i` 上單射」的性質。
- `idx x`：若 `x` 在某個 `S i` 裡，挑出這個 `i`；否則隨便給 `0`（反正用不到）。
- `hidx`：證明 `x ∈ S (idx x)`。`simp only [hx, ↓reduceDIte]` 利用 `hx` 把 `if` 的條件判為真並化簡掉（`↓reduceDIte` 是專門化簡「條件已知的依賴型 if」的 simp 程序）。

```lean
  refine ⟨fun x => pair (idx x, f (idx x) x), fun x y hx hy hxy => ?_⟩
  have h' := pair_injective hxy
  simp only [Prod.mk.injEq] at h'
  have hy' := hidx y hy
  have h2 := h'.2
  rw [← h'.1] at hy' h2
  exact hf (idx x) x y (hidx x hx) hy' h2
```

- 編號函式是 `x ↦ pair (idx x, f (idx x) x)`。
- `pair_injective hxy` 得到兩個有序對相等；`Prod.mk.injEq` 把「有序對相等」化成「兩個分量各自相等」，所以 `h'.1 : idx x = idx y`、`h'.2 : f (idx x) x = f (idx y) y`。
- `rw [← h'.1] at hy' h2`：把 `idx y` 都換成 `idx x`，現在 `y ∈ S (idx x)` 且 `f (idx x) x = f (idx x) y`。
- 最後套用 `f (idx x)` 在 `S (idx x)` 上的單射性。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `lfp_le` | `F s ⊆ s` ⇒ `lfp F ⊆ s` | 按 `lfp` 的定義直接套用。 |
| `lfp_prefixed` | 單調時 `F (lfp F) ⊆ lfp F` | 見精講。 |
| `lfp_least` | `F s = s` ⇒ `lfp F ⊆ s`（最小性） | 不動點當然是前不動點，用 `lfp_le`。 |
| `compl_subset_compl` | `s ⊆ t` ⇒ `tᶜ ⊆ sᶜ` | 證明項 `fun _ ha hs => ha (h hs)`。 |
| `sbMap_mono` | `sbMap f g` 單調 | 兩次 `compl_subset_compl` 夾兩次 `Set.image_mono`。 |
| `tri_add_lt` | `s < t` ⇒ `T(s) + s < T(t)`（前一條對角線的編號都比下一條小） | 對 `t` 歸納，分 `s < t` 或 `s = t`，`omega` 收尾。 |
| `pair_unpair` | `pair (unpair n) = n` | 對 `n` 歸納，依 `unpair n` 的形狀 `(0, b)` 或 `(a+1, b)` 分情況，`omega` 收尾。 |
| `pair_injective` | Cantor 配對是單射 | 先用 `tri_add_lt` 與三一律證 `a + b = c + d`，再由 `omega` 得 `b = d`、`a = c`。 |
| `pair_bijective` | `pair : ℕ × ℕ → ℕ` 是雙射 | 單射＋滿射（原像取 `unpair n`）。 |
| `zigzag_bijective` | `zigzag : ℤ → ℕ` 是雙射 | 單射：對兩數的正負分四種情況用 `omega`；滿射：看 `n` 的奇偶，取 `Int.ofNat (n/2)` 或 `Int.negSucc (n/2)`。 |
| `countable_nat` | `ℕ` 可數 | 恆等函式。 |
| `countable_int` | `ℤ` 可數 | 用 `zigzag` 的單射性。 |
| `countable_prod` | 兩個可數型別的乘積可數 | 編號 `(x₁, x₂) ↦ pair(f x₁, g x₂)`，用 `pair_injective` 與 `Prod.ext`。 |
| `not_countable_set_nat` | `Set ℕ` 不可數 | 若 `g : Set ℕ → ℕ` 單射，定義 `F n = {x | ∃ s, g s = n ∧ x ∈ s}`，則 `F (g s) = s`，`F` 是滿射，與 `Fn.cantor` 矛盾。 |

## 本章值得注意的 Lean 寫法

- **`attribute [local instance] Classical.propDecidable`**：Lean 的 `if c then … else …` 要求條件 `c` 是「可判定的」（Decidable，有演算法判斷真假）。像 `a ∈ S` 這種一般命題沒有演算法，這行指令宣告「在本節中，用古典邏輯把每個命題都當成可判定」，`local` 表示只在本節（`section SB`）有效。
- **`open scoped Classical in`**：效果類似，只作用在緊接著的那一個宣告（`countable_iUnion`）。
- **依賴型 `if h : c then … else …`**：分支裡可以用到條件成立／不成立的證明 `h`。化簡它時可用 `split`（拆成兩個分支）或 `simp only [hx, ↓reduceDIte]`。
- **`split` 與 `next h' => …`**：`split` 把目標中的 `if`／`match` 拆成多個情況；`next h' =>` 替該情況自動產生的假設取名。
- **`refine ⟨ginv, fun a a' heq => ?_, fun b => ?_⟩`**：一次給出部分答案，`?_` 是待填的洞，之後用 `·` 逐一處理。
- **`heq ▸ e`**：「沿等式 `heq` 運送」——把證明 `e` 的型別中的某個東西換成等式另一邊。
- **`exfalso`**：把目標改成 `False`，適用於「這種情況不可能發生」的分支。
- **`match unpair n with | (0, b) => … | (a + 1, b) => …`**：依結果的形狀分情況；證明 `pair_unpair` 時要用 `revert ih` 與 `cases unpair n` 讓 Lean 看到具體形狀。
- **`all_goals first | (congr 1; omega) | omega`**（`zigzag_bijective`）：對所有剩下的目標，依序嘗試幾種做法，第一個成功的就採用。`congr 1` 把 `Int.ofNat n = Int.ofNat m` 化成 `n = m`。
- **`funext` 與 `propext`**（`not_countable_set_nat`）：證明兩個集合（函式）相等，用 `funext` 逐點比較；逐點是兩個命題相等，用 `propext` 化成「若且唯若」。
- **`Prod.mk.injEq`、`Prod.ext`**：有序對相等 ⇔ 分量各自相等。

## 小結

本章先證 Knaster–Tarski 不動點定理，再用它造出 Schröder–Bernstein 定理所需的分割集合 `S`，完成「雙向單射 ⇒ 雙射」。可數性部分用三角數寫出 Cantor 配對，證明 `ℕ × ℕ`、`ℤ` 與 `ℕ` 等勢，可數個可數集的聯集可數，並由第 28 章的 Cantor 定理得出 `Set ℕ` 不可數。目前函式庫中沒有其他模組 `import Minilib.SetTheory`，它是一個獨立收尾的主題章。
