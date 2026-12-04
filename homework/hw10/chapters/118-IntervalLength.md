# 第 118 章　IntervalLength：閉區間的外測度等於長度

> 原始檔：`Minilib/IntervalLength.lean`（約 119 行）　依賴：`LebesgueOuter`（第 116 章）、`HeineBorelCover`（第 117 章）　新增公理：無

## 本章重點

本章證明勒貝格外測度最基本、也最重要的「校準」性質：對 `0 ≤ p ≤ q ≤ 1`，

```
λ*([p, q]) = q − p
```

也就是說，第 116 章（`LebesgueOuter`）用「區間覆蓋總長的下確界」定義出來的外測度 `lebOuter`，量閉區間時恰好得到我們熟悉的「長度」。招牌定理是 `lebOuter_Icc`；為了證它，本章先證明一個純組合的引理 `finite_cover_length`：**有限個開區間蓋住 `[p, q]`，它們的長度總和一定 `≥ q − p`**。

這個結果是第 121 章（`LebesgueMeasure`）的基礎：在那裡會說「區間是可測集，而且測度等於長度」。

## 數學背景

### 外測度回顧

第 116 章定義了 `[0, 1]` 上的 **勒貝格外測度（Lebesgue outer measure）** `λ*`：

- 用一列開區間 `(aₙ, bₙ)` 去蓋住 `A ∩ [0, 1]`（注意：本庫只關心 `[0, 1]` 裡面的部分），
- 算這列區間的總長 `∑ (bₙ − aₙ)`，
- 對所有可能的覆蓋取**下確界**（infimum，最大的下界），就是 `λ*(A)`。

直觀上：`λ*(A)` 是「用區間去包 `A`，最少要花多少總長度」。

### 為什麼 `λ*([p, q]) = q − p` 不是廢話？

「`≤`」很簡單：只用一個稍微大一點的區間 `(p − δ, q + δ)` 去包，總長 `q − p + 2δ`，δ 可以任意小。

「`≥`」才是難點：你要證明**任何**可數無限個開區間，只要蓋住 `[p, q]`，總長就至少 `q − p`。可數無限多個區間有可能很「狡猾」——例如有理數只有可數個，可以用總長任意小的區間把所有有理數蓋住。為什麼不能用同樣的手法蓋住整個 `[p, q]`？答案是 **Heine–Borel**（第 117 章）：閉區間的覆蓋可以縮成有限個；而有限個區間的情形可以用歸納法直接處理。

### 有限覆蓋引理的紙筆證明

**命題**：若 `N` 個開區間 `(a₀, b₀), …, (a_{N−1}, b_{N−1})` 蓋住 `[p, q]`（`p ≤ q`），則 `q − p ≤ ∑ (bₙ − aₙ)`。

對 `N` 歸納：

- `N = 0`：零個區間不可能蓋住非空的 `[p, q]`（至少 `p` 要被蓋），所以這種情況根本不會發生。
- `N + 1`：右端點 `q` 一定在某個區間 `(a_k, b_k)` 裡，所以 `a_k < q < b_k`。
  - 若 `a_k < p`：這一個區間就已經包住整個 `[p, q]`，所以 `q − p < b_k − a_k ≤ 總和`。
  - 若 `a_k ≥ p`：區間 `(a_k, b_k)` 負責了 `(a_k, q]`；剩下的 `[p, a_k]` 必須被**其餘 `N` 個**區間蓋住（因為 `(a_k, b_k)` 本身不含 `a_k` 以左的點）。由歸納假設，其餘 `N` 個的總長 `≥ a_k − p`。所以總和 `≥ (a_k − p) + (b_k − a_k) = b_k − p > q − p`。

技術細節：「拿掉第 `k` 個，剩下的重新編號」需要一個小工具，這就是 `removeAt`。

## 定義與符號

### `removeAt`：拿掉第 `k` 項

```lean
/-- 拿掉第 `k` 項。 -/
def removeAt {β : Type} (k : Nat) (f : Nat → β) : Nat → β := fun n => if n < k then f n else f (n + 1)
```

- `f : Nat → β` 是一個數列，`k` 是要拿掉的位置。
- 新數列在 `n < k` 時照抄 `f n`；在 `n ≥ k` 時取 `f (n + 1)`，也就是把 `k` 之後的項整體往前挪一格。
- 例：`f = (f₀, f₁, f₂, f₃, …)`，`removeAt 1 f = (f₀, f₂, f₃, …)`。

### `Icc`：閉區間

```lean
/-- 閉區間 `[p, q]`。 -/
def Icc (p q : Real) : Set Real := fun x => p ≤ x ∧ x ≤ q
```

本庫的集合 `Set Real` 就是「實數 → 命題」的函式（第 11 章），`x ∈ Icc p q` 意思就是 `p ≤ x ∧ x ≤ q`。名稱 `Icc` 是「Interval, closed, closed」的縮寫。

### 沿用的符號（第 116 章、第 18 章）

- `partialSum u n`：前 `n` 項和 `u 0 + ⋯ + u (n−1)`（第 18 章 `Series`）。
- `HasSum u S`：級數 `∑ u` 收斂到 `S`。
- `Covers a b A`：`aₙ ≤ bₙ` 且開區間列 `(aₙ, bₙ)` 覆蓋 `A ∩ [0, 1]`。
- `coverSums A`：所有覆蓋的總長所成的集合。
- `lebOuter A`：`coverSums A` 的下確界。
- `lebOuter_spec`：下確界的兩條性質——它是下界；任何下界都 `≤` 它。
- `lebOuter_le`：任何覆蓋總長都 `≥ lebOuter A`。

## 招牌定理精講

### 定理：`Minilib.MeasureTheory.finite_cover_length`

- **Lean 敘述**：

```lean
theorem finite_cover_length : ∀ (N : Nat) (a b : Nat → Real) (p q : Real), (∀ n, a n ≤ b n) → p ≤ q →
    (∀ x, p ≤ x → x ≤ q → ∃ n, n < N ∧ a n < x ∧ x < b n) → q - p ≤ partialSum (fun n => b n - a n) N
```

- **白話翻譯**：
  - `N`：用幾個區間；`a b`：區間的左右端點；`p q`：被覆蓋的閉區間。
  - `∀ n, a n ≤ b n`：每個區間長度非負。
  - `p ≤ q`：`[p, q]` 非空。
  - 第三個前提：前 `N` 個區間 `(aₙ, bₙ)` 覆蓋 `[p, q]`。
  - 結論：`q − p ≤ (b₀ − a₀) + ⋯ + (b_{N−1} − a_{N−1})`。
  - 一句話：**有限個開區間覆蓋閉區間，總長至少是閉區間的長度。**

- **證明思路**：如前面「數學背景」所述，對 `N` 歸納，看 `q` 落在哪個區間，再分 `a_k < p` 或 `a_k ≥ p` 兩種情況。

- **Lean 證明逐段解說**：

這個定理是用**模式比對（pattern matching）寫的遞迴證明**：`| 0, … => …` 是基底，`| N + 1, … => …` 是歸納步驟，在裡面直接呼叫 `finite_cover_length N …` 就是使用歸納假設。

**基底 `N = 0`：**

```lean
  | 0, _, _, p, _, _, hpq, hc => by obtain ⟨n, hn, _⟩ := hc p (le_refl p) hpq; omega
```

覆蓋條件說 `p` 落在某個 `n < 0` 的區間裡——但沒有自然數 `< 0`，`omega` 直接看出 `hn : n < 0` 矛盾。

**歸納步驟，前置工作：**

```lean
  | N + 1, a, b, p, q, hab, hpq, hc => by
    obtain ⟨k, hk, hk1, hk2⟩ := hc q hpq (le_refl q)
    have hsplit := partialSum_removeAt (fun n => b n - a n) N k (by omega)
    have hrest : 0 ≤ partialSum (removeAt k fun n => b n - a n) N :=
      partialSum_nonneg (fun n => by unfold removeAt; split <;> (have := hab n; have := hab (n + 1); grind)) N
    rw [hsplit]
```

- 找出含 `q` 的區間編號 `k`（`a k < q < b k`）。
- `hsplit`（用下面的 `partialSum_removeAt`）把「`N+1` 項的總和」拆成「拿掉第 `k` 項後的 `N` 項總和 + 第 `k` 項」。
- `hrest`：剩下 `N` 項的總和非負（每一項長度都 `≥ 0`）。`split` 把 `removeAt` 裡的 `if` 拆成兩種情況。
- `rw [hsplit]` 把目標改寫成 `q − p ≤ (其餘總和) + (b k − a k)`。

**情況一：`a k < p`。**

```lean
    by_cases hp : a k < p
    · grind
```

此時 `q − p < b k − a k`，加上其餘總和 `≥ 0`，`grind` 直接用線性不等式完成。

**情況二：`a k ≥ p`，對 `[p, a k]` 用歸納假設。**

```lean
    · have ih := finite_cover_length N (removeAt k a) (removeAt k b) p (a k)
        (fun n => by unfold removeAt; split <;> exact hab _) (by grind) (fun x h1 h2 => by
          obtain ⟨n, hn, hx1, hx2⟩ := hc x h1 (by grind)
          have hnk : n ≠ k := fun e => by rw [e] at hx1; grind
          rcases Nat.lt_or_ge n k with h' | h'
          · exact ⟨n, by omega, …（省略）⟩
          · exact ⟨n - 1, by omega, …（省略）⟩)
```

- 對拿掉第 `k` 個之後的 `N` 個區間、以及閉區間 `[p, a k]` 呼叫歸納假設。
- 需要證明「其餘 `N` 個區間蓋住 `[p, a k]`」：任取 `x ∈ [p, a k]`，原本的覆蓋給出某個 `n` 使 `x ∈ (a n, b n)`。
  - `hnk`：`n ≠ k`，因為 `x ≤ a k`，不可能 `a k < x`。
  - 若 `n < k`，它在新編號裡還是第 `n` 個；若 `n > k`，它在新編號裡變成第 `n − 1` 個。這兩種情況用 `rcases Nat.lt_or_ge n k` 分開處理，省略的部分是把 `removeAt` 展開、用 `ite_eq_left`/`ite_eq_right` 消掉 `if`。

**收尾：**

```lean
      have e : (removeAt k fun n => b n - a n) = fun n => removeAt k b n - removeAt k a n := by
        funext n; unfold removeAt; split <;> rfl
      rw [e]; grind
```

`e` 說「先相減再拿掉第 `k` 項」等於「各自拿掉再相減」（`funext` 表示逐點證明兩個函式相等）。改寫後，`ih` 給出 `a k − p ≤ 其餘總和`，再加上 `q < b k`，`grind` 得到 `q − p ≤ 其餘總和 + (b k − a k)`。

---

### 定理：`Minilib.MeasureTheory.lebOuter_Icc`

- **Lean 敘述**：

```lean
theorem lebOuter_Icc {p q : Real} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : lebOuter (Icc p q) = q - p := by
```

- **白話翻譯**：
  - `hp`、`hpq`、`hq`：`0 ≤ p ≤ q ≤ 1`，也就是 `[p, q]` 是 `[0, 1]` 裡的閉區間（本庫的外測度只看 `[0, 1]`）。
  - 結論：`[p, q]` 的勒貝格外測度等於 `q − p`。

- **證明思路**：用 `le_antisymm` 拆成兩個不等式。
  1. `λ*([p, q]) ≤ q − p`：對任意 `ε > 0`，取 `δ = ε/2`，單一區間 `(p − δ, q + δ)` 是一個覆蓋，總長 `q − p + ε`，所以 `λ* ≤ q − p + ε`。ε 任意小 ⇒ `λ* ≤ q − p`。
  2. `λ*([p, q]) ≥ q − p`：證明 `q − p` 是所有覆蓋總長的下界。任取一個覆蓋，Heine–Borel 給出前 `N` 個就夠，有限覆蓋引理給出 `q − p ≤ 前 N 項和`，而前 `N` 項和 `≤` 整個級數的和（因為每項非負）。

- **Lean 證明逐段解說**：

**`≤` 方向：**

```lean
  apply le_antisymm
  · apply le_of_forall_pos_le; intro ε hε
    have h2 : (0 : Real) < 1 + 1 := by grind
    have i2 : (1 + 1) * inv (1 + 1 : Real) = 1 := mul_inv_cancel _ (fun e => h2.2 e.symm)
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * inv (1 + 1) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; exact mul_pos hε (inv_pos h2)
    have hδε : δ + δ = ε := by rw [hδ]; grind
    have := lebOuter_le (single_cover (A := Icc p q) (c := p - δ) (d := q + δ) (by grind)
      (fun x hx _ _ => ⟨by have := hx.1; grind, by have := hx.2; grind⟩))
    grind
```

- `le_of_forall_pos_le`（本章自證的小引理）：要證 `x ≤ y`，只要證「對所有 `ε > 0`，`x ≤ y + ε`」。
- 本庫沒有 `/` 的方便寫法，`ε/2` 寫成 `ε * inv (1 + 1)`；`i2` 是「`2 · (1/2) = 1`」，`hδε` 是 `δ + δ = ε`。
- `obtain ⟨δ, hδ⟩ : ∃ δ, δ = … := ⟨_, rfl⟩` 是「給一個式子取名字」的小技巧，讓後面的 `grind` 把 `δ` 當成一個變數處理。
- `single_cover`（本章引理）：只要每個 `x ∈ A ∩ [0, 1]` 都在 `(c, d)` 裡，`d − c` 就在 `coverSums A` 裡。這裡 `d − c = q − p + 2δ = q − p + ε`。
- `lebOuter_le` 得到 `λ*([p, q]) ≤ q − p + ε`，`grind` 收尾。

**`≥` 方向：**

```lean
  · refine (lebOuter_spec (Icc p q)).2 (q - p) fun S ⟨a, b, ⟨hab, hc⟩, hS⟩ => ?_
    obtain ⟨N, hN⟩ := finite_subcover (p := p) (q := q) (a := a) (b := b)
      (fun x h1 h2 => hc x ⟨h1, h2⟩ (le_trans _ _ _ hp h1) (le_trans _ _ _ h2 hq))
    have h1 := finite_cover_length N a b p q hab hpq hN
    have h2 := le_lim_of_mono (partialSum_mono fun n => by have := hab n; grind) hS N
    exact le_trans _ _ _ h1 h2
```

- `(lebOuter_spec _).2 (q - p) …`：下確界的「最大下界」性質——只要證明 `q − p` 是 `coverSums` 的下界即可。於是任取一個覆蓋（端點 `a b`、覆蓋性 `hc`、總長 `S`）。
- `finite_subcover`（第 117 章）：因為 `[p, q] ⊆ [0, 1]`，原覆蓋確實蓋住整個 `[p, q]`，於是存在 `N` 使前 `N` 個就夠。
- `h1`：有限覆蓋引理，`q − p ≤ partialSum … N`。
- `h2`：`le_lim_of_mono`（第 18 章）——遞增數列的每一項都 `≤` 它的極限。部分和遞增是因為每一項 `bₙ − aₙ ≥ 0`。
- `le_trans` 串起來：`q − p ≤ 前 N 項和 ≤ S`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `partialSum_removeAt` | 前 `N+1` 項和 = 拿掉第 `k` 項後的前 `N` 項和 + 第 `k` 項（需 `k ≤ N`） | 對 `N` 歸納；分 `k < N+1`（用歸納假設）或 `k = N+1`（兩邊前 `N+1` 項逐項相同，用 `partialSum_congr'`）。 |
| `le_of_forall_pos_le` | 若對所有 `ε > 0` 都有 `x ≤ y + ε`，則 `x ≤ y` | 反證：若 `y < x`，取 `ε = (x − y)/2` 得矛盾。 |
| `single_cover` | 單一開區間 `(c, d)` 蓋住 `A ∩ [0,1]` ⇒ `d − c ∈ coverSums A` | 構造「第 0 項為 `(c, d)`、其餘為 `(0, 0)`」的區間列，用 `eventually_const_hasSum`（第 104 章）算出級數和。 |

## 本章值得注意的 Lean 寫法

- **用模式比對寫歸納證明**：`theorem foo : ∀ (N : Nat) …, … | 0, … => … | N + 1, … => …`。在 `N + 1` 分支裡直接呼叫 `foo N …` 就是歸納假設；Lean 會自動檢查遞迴呼叫的參數變小了（結構遞迴），所以不需要寫 `termination_by`。
- **`split`**：目標裡有 `if … then … else …` 時，把它拆成「條件成立」與「條件不成立」兩個子目標。`split <;> tac` 的 `<;>` 表示「對每個子目標都執行 `tac`」。
- **`ite_eq_left h` / `ite_eq_right h`**：已知條件成立（或不成立）時，把 `if c then x else y` 改寫成 `x`（或 `y`）。`ite` 是 if-then-else 的內部名稱。
- **`funext n`**：要證兩個函式相等，改成證明它們在每個 `n` 的值相等（函式外延性）。
- **`refine … fun S ⟨a, b, ⟨hab, hc⟩, hS⟩ => ?_`**：在 `fun` 的參數位置直接用匿名建構子拆開假設，相當於先 `intro` 再 `obtain`。
- **具名參數 `(p := p) (q := q)`**：呼叫函式時指定隱式參數的值，避免 Lean 猜錯。
- **`show 型別`**：把目標換成一個「定義上相等」但寫法更清楚的式子，方便接下來的 `rw`。

## 小結

本章先用歸納法證出「有限覆蓋總長 ≥ 區間長」，再配合第 117 章的 Heine–Borel 把無限覆蓋縮成有限，得到 `λ*([p, q]) = q − p`。這是勒貝格測度「量長度量得對」的保證。第 121 章（`LebesgueMeasure`）會 `import Minilib.IntervalLength`，用 `lebOuter_Icc` 說明區間的勒貝格測度等於長度。
