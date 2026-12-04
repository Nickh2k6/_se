# 第 117 章　HeineBorelCover：閉區間的有限子覆蓋（Heine–Borel 定理）

> 原始檔：`Minilib/HeineBorelCover.lean`（約 51 行）　依賴：`Sequence`（第 17 章）　新增公理：無

## 本章重點

這一章只有一個定理 `finite_subcover`，它就是大名鼎鼎的 **Heine–Borel 定理（開覆蓋版）**：如果閉區間 `[p, q]` 被一列（可數無限多個）開區間 `(aₙ, bₙ)` 蓋住，那麼其實只要用**前 `N` 個**開區間就能把 `[p, q]` 蓋住。

這個結果看起來很「理所當然」，但它其實需要實數的**完備性**（completeness，直觀上就是「實數線上沒有洞」）才能證明。本章借用第 17 章（`Sequence`）的 Bolzano–Weierstrass 定理來提供完備性。

在整個函式庫裡，本章是勒貝格測度（Lebesgue measure）路線的一塊關鍵拼圖：第 118 章（`IntervalLength`）要證明「閉區間 `[a, b]` 的勒貝格外測度恰好是 `b − a`」，其中「不會比 `b − a` 小」那一半，正是靠本章把無限覆蓋縮成有限覆蓋。

## 數學背景

### 什麼是「覆蓋」？

說一族集合 **覆蓋（cover）** 集合 `K`，意思是 `K` 裡的每一個點，都至少落在其中某一個集合裡。若這族集合都是開區間，就叫 **開覆蓋（open cover）**。

例子：`[0, 1]` 可以被下面這列開區間覆蓋：

- `(−0.1, 0.1)`、`(0.05, 0.3)`、`(0.25, 0.6)`、`(0.5, 1.1)`、然後後面再接無限多個隨便什麼區間……

顯然只用前四個就夠了。Heine–Borel 定理說：**對閉區間，永遠是這樣**——不管你給的開覆蓋多麼複雜，一定可以只挑出「前面有限個」就蓋住。

### 為什麼「閉」很重要？

反例：開區間 `(0, 1)` 被 `(1/(n+2), 1)`（`n = 0, 1, 2, …`）覆蓋，但任何有限個都只能蓋到 `(1/(N+1), 1)`，靠近 0 的點蓋不到。問題就出在端點 0 不屬於 `(0, 1)`——缺了端點，覆蓋可以「無限逼近卻永遠蓋不完」。閉區間包含端點，就沒有這種漏洞。

### 紙筆證明（反證法）

1. 假設結論錯：對每個 `N`，前 `N` 個區間都蓋不住 `[p, q]`。那麼對每個 `N` 可以挑一個點 `x_N ∈ [p, q]`，它**不在**前 `N` 個區間中的任何一個裡。
2. 數列 `x_0, x_1, x_2, …` 全落在 `[p, q]` 裡，是有界數列。由 **Bolzano–Weierstrass 定理**（有界數列一定有聚點），存在一點 `L`，使得數列無限多次跑到 `L` 附近。
3. 因為 `[p, q]` 是閉的，`L` 也在 `[p, q]` 裡。
4. 既然 `L ∈ [p, q]`，按假設它被某個區間 `(a_k, b_k)` 蓋住。取 `ε = min(L − a_k, b_k − L) > 0`，則 `L` 的 ε 鄰域整個在 `(a_k, b_k)` 裡。
5. 數列無限多次靠近 `L`，所以可以找到某個 `n ≥ k + 1`，使得 `|x_n − L| < ε`，因而 `x_n ∈ (a_k, b_k)`。
6. 但 `x_n` 的選法保證它不在前 `n` 個區間裡，而 `k < n`——矛盾！

**聚點（cluster point）**：點 `L` 叫數列的聚點，意思是「對任何 ε > 0，數列中有無限多項跟 `L` 的距離小於 ε」。本庫的 Bolzano–Weierstrass 就是用這個形式敘述的（見下方）。

## 定義與符號

本章沒有新定義，沿用第 12 章（`Real`）的實數型別 `Real`、絕對值 `abs`，以及第 17 章（`Sequence`）的 Bolzano–Weierstrass 定理。它在第 17 章的敘述是：

```lean
theorem bolzano_weierstrass {u : Nat → Real} {B : Real} (hB : ∀ n, abs (u n) ≤ B) :
    ∃ L, ∀ ε, 0 < ε → ∀ N, ∃ n, N ≤ n ∧ abs (u n - L) < ε := by
```

白話：數列 `u` 被 `B` 界住，則存在 `L`，使得對任何 `ε > 0` 和任何起點 `N`，都能在 `N` 之後找到某項 `u n` 跟 `L` 的距離 `< ε`。這正是「`L` 是聚點」。

在本章中，「一列開區間」用兩個數列 `a b : Nat → Real` 表示：第 `n` 個區間是 `(a n, b n)`。「`x` 在第 `n` 個區間裡」寫成 `a n < x ∧ x < b n`。

## 招牌定理精講

### 定理：`Minilib.RealAnalysis.finite_subcover`

- **Lean 敘述**：

```lean
theorem finite_subcover {p q : Real} {a b : Nat → Real}
    (h : ∀ x, p ≤ x → x ≤ q → ∃ n, a n < x ∧ x < b n) :
    ∃ N, ∀ x, p ≤ x → x ≤ q → ∃ n, n < N ∧ a n < x ∧ x < b n := by
```

- **白話翻譯**：
  - `p q : Real`：閉區間 `[p, q]` 的兩端。
  - `a b : Nat → Real`：一列開區間 `(a 0, b 0), (a 1, b 1), …`。
  - 假設 `h`：對 `[p, q]` 中每個 `x`，存在某個 `n` 使 `x ∈ (a n, b n)`——也就是這列開區間覆蓋 `[p, q]`。
  - 結論：存在 `N`，使得 `[p, q]` 中每個 `x` 都落在某個編號 `n < N` 的區間裡——前 `N` 個就夠了。
  - 一句話：**閉區間的任何可數開覆蓋都有有限子覆蓋（而且可以取成「前 N 個」）。**

- **證明思路**：就是上面的六步反證法。

- **Lean 證明逐段解說**：

**第一段：進入反證，並為每個 `N` 選出「沒被蓋住的點」。**

```lean
  refine Classical.byContradiction fun hno => ?_
  have hx : ∀ N, ∃ x, (p ≤ x ∧ x ≤ q) ∧ ∀ n, n < N → ¬ (a n < x ∧ x < b n) := fun N =>
    Classical.byContradiction fun hN => hno ⟨N, fun x h1 h2 => Classical.byContradiction fun hx' =>
      hN ⟨x, ⟨h1, h2⟩, fun n hn hin => hx' ⟨n, hn, hin⟩⟩⟩
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice hx
```

- `Classical.byContradiction`：反證法。`hno` 是「結論不成立」的假設。
- `hx` 把 `hno` 翻譯成正面敘述：對每個 `N`，存在 `x ∈ [p, q]`，它不在任何 `n < N` 的區間裡。這裡又用了兩層 `byContradiction`，因為「¬∃N, ∀x, …」要推出「∀N, ∃x, ¬…」需要古典邏輯（排中律）。
- `Classical.axiomOfChoice hx`：**選擇公理**。`hx` 只說「每個 `N` 都**存在**這樣的 `x`」，選擇公理把它變成一個**函式** `u : Nat → Real`，`u N` 就是替 `N` 選好的那個點。`hu N` 是 `u N` 滿足的性質。這對應紙筆證明的第 1 步。

**第二段：數列有界，套 Bolzano–Weierstrass。**

```lean
  have hB : ∀ n, abs (u n) ≤ abs p + abs q := fun n => by
    have := (hu n).1; grind [LinearOrderedField.abs]
  obtain ⟨L, hL⟩ := bolzano_weierstrass hB
```

- 因為 `p ≤ u n ≤ q`，所以 `|u n| ≤ |p| + |q|`。`grind [LinearOrderedField.abs]` 會把絕對值展開成分情況的定義，再用線性不等式推理完成。
- 得到聚點 `L` 與它的性質 `hL`。對應第 2 步。

**第三段：證明 `L ∈ [p, q]`。**

```lean
  have hLp : p ≤ L := Classical.byContradiction fun hc => by
    obtain ⟨n, _, hn⟩ := hL (p - L) (by grind) 0
    have := (hu n).1; grind [LinearOrderedField.abs]
  have hLq : L ≤ q := Classical.byContradiction fun hc => by
    obtain ⟨n, _, hn⟩ := hL (L - q) (by grind) 0
    have := (hu n).1; grind [LinearOrderedField.abs]
```

- 若 `L < p`，取 `ε = p − L > 0`，聚點性質給出某個 `u n` 滿足 `|u n − L| < p − L`，於是 `u n < p`，跟 `u n ≥ p` 矛盾。`L ≤ q` 同理。對應第 3 步（「閉集包含自己的聚點」）。

**第四段：`L` 被某個 `(a_k, b_k)` 蓋住，取安全距離 ε。**

```lean
  obtain ⟨k, hk1, hk2⟩ := h L hLp hLq
  -- `ε = min(L − aₖ, bₖ − L)`
  obtain ⟨ε, hε, he1, he2⟩ : ∃ ε : Real, 0 < ε ∧ ε ≤ L - a k ∧ ε ≤ b k - L := by
    rcases le_total (L - a k) (b k - L) with h' | h'
    · exact ⟨L - a k, by grind, le_refl _, h'⟩
    · exact ⟨b k - L, by grind, h', le_refl _⟩
```

- `le_total` 給出「`L − a k ≤ b k − L` 或反過來」兩種情況，`rcases` 分開處理，各自取較小的那個當 ε。這就是手寫 `min`。對應第 4 步。

**第五段：找到落進 `(a_k, b_k)` 的 `u n`，得到矛盾。**

```lean
  obtain ⟨n, hn, hnL⟩ := hL ε hε (k + 1)
  exact (hu n).2 k (by omega) ⟨by grind [LinearOrderedField.abs], by grind [LinearOrderedField.abs]⟩
```

- 以起點 `k + 1` 套聚點性質，得到 `n ≥ k + 1` 且 `|u n − L| < ε`。
- `(hu n).2 k (by omega)`：`u n` 不在任何編號 `< n` 的區間裡，特別是第 `k` 個（`omega` 證 `k < n`）。
- 後面的 `⟨…, …⟩` 證明 `a k < u n` 且 `u n < b k`（由 `|u n − L| < ε ≤ L − a k` 等推出），餵進去就得到 `False`。對應第 5、6 步。

## 其他定理一覽

本章只有 `finite_subcover` 一個定理。

## 本章值得注意的 Lean 寫法

- **`Classical.byContradiction fun h => …`**：反證法。給它一個「從 `¬目標` 推出 `False`」的函式，它就證明目標。`refine … ?_` 讓剩下的部分留成新目標。
- **`Classical.axiomOfChoice`**：把 `∀ N, ∃ x, P N x` 轉成 `∃ u : Nat → Real, ∀ N, P N (u N)`。這是把「每個都存在」變成「一個選擇函式」的標準手法；在紙筆數學裡常常不明說，但 Lean 必須明確寫出。
- **`obtain ⟨ε, hε, he1, he2⟩ : 敘述 := by …`**：先寫出一個存在性敘述並當場證明，然後立刻拆開。這種「帶型別註記的 `obtain`」讓你在證明中途定義一個帶性質的量。
- **`rcases le_total x y with h' | h'`**：`le_total` 說 `x ≤ y ∨ y ≤ x`，`rcases … with h' | h'` 把「或」拆成兩個分支。
- **`grind [LinearOrderedField.abs]`**：把 `abs` 的定義交給 `grind` 展開，讓它處理含絕對值的線性不等式。
- 匿名建構子 `⟨…, …⟩` 用來組出 `∧` 與 `∃` 的證明（見第 1 章）。

## 小結

本章用反證法加上 Bolzano–Weierstrass（實數完備性），證明了閉區間的任何可數開覆蓋都能縮成前 `N` 個。這是「緊緻性（compactness）」最原始的形式。下一章第 118 章（`IntervalLength`）會直接 `import Minilib.HeineBorelCover`，用它證明閉區間的勒貝格外測度不小於區間長度。
