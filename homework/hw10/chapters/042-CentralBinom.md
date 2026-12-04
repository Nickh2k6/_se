# 第 42 章　CentralBinom：中央二項式係數

> 原始檔：`Minilib/CentralBinom.lean`（約 40 行）　依賴：`Vandermonde`（第 41 章）　新增公理：無

## 本章重點

**中央二項式係數**（central binomial coefficient）指的是 `C(2n, n)`，也就是 Pascal 三角形第 `2n` 列正中間那個數（1, 2, 6, 20, 70, …）。本章證明兩件事：

1. **`sum_choose_sq`**：`Σ_{k=0}^{n} C(n, k)² = C(2n, n)`——直接把上一章的 Vandermonde 恆等式取 `m = r = n`。
2. **`central_le_four_pow`**：`C(2n, n) ≤ 4ⁿ`——因為它只是 `Σ_k C(2n, k) = 2²ⁿ = 4ⁿ` 裡面的一項。

這是一個很短的模組，但上界 `C(2n, n) ≤ 4ⁿ` 是數論裡估計質數分布（例如 Bertrand 公設的證明）時常用的基本不等式。

## 數學背景

### 平方和等於中央係數

第 41 章證明了 Vandermonde 恆等式 `Σ_{k≤r} C(m, k)·C(n, r − k) = C(m + n, r)`。取 `m = n`、`r = n`：

`Σ_{k≤n} C(n, k)·C(n, n − k) = C(2n, n)`。

再用二項式係數的**對稱性** `C(n, n − k) = C(n, k)`（從 `n` 個裡選 `k` 個帶走，等同選 `n − k` 個留下），左邊就變成 `Σ C(n, k)²`。

例：`n = 2`：`1² + 2² + 1² = 6 = C(4, 2)`。

### 上界 `4ⁿ`

二項式定理告訴我們 `Σ_{k=0}^{2n} C(2n, k) = 2²ⁿ = 4ⁿ`（第 22 章的 `sum_choose_nat`）。每一項都是非負整數，所以任何單獨一項都不超過總和，特別是中間那一項 `C(2n, n) ≤ 4ⁿ`。

這個估計很粗糙（實際上 `C(2n, n)` 大約是 `4ⁿ / √(πn)`），但對很多應用已經夠用。

## 定義與符號

本章沒有新定義，沿用第 6 章（`Binomial`）的 `choose` 與第 22 章（`ChooseIdent`）的自然數有限和 `sumN f m = f 0 + ⋯ + f (m − 1)`。注意 Lean 裡 `2n` 寫成 `n + n`，例如 `choose (n + n) n`。

用到的外部結果：

- `vandermonde`（第 41 章）：`sumN (fun k => choose m k * choose n (r - k)) (r + 1) = choose (m + n) r`。
- `choose_symm`（第 6 章）：`k ≤ n → choose n k = choose n (n - k)`。
- `sum_choose_nat`（第 22 章）：`sumN (choose n) (n + 1) = 2 ^ n`。
- `sumN_congr`（第 41 章）：求和範圍內逐項相等 ⇒ 和相等。

## 招牌定理精講

### 定理：`Binomial.sum_choose_sq`

- **Lean 敘述**：

```lean
/-- **`Σ_{k≤n} C(n, k)² = C(2n, n)`**。 -/
theorem sum_choose_sq (n : Nat) : sumN (fun k => choose n k * choose n k) (n + 1) = choose (n + n) n := by
```

- **白話翻譯**：對任意自然數 `n`，把 `k = 0, …, n` 的 `C(n, k) · C(n, k)` 加起來（共 `n + 1` 項），等於 `C(2n, n)`。
- **證明思路**：右邊用 Vandermonde（`m = r = n`）換成 `Σ C(n, k)·C(n, n − k)`；然後逐項用對稱性。
- **Lean 證明逐段解說**：

```lean
  rw [← vandermonde n n n]
  exact sumN_congr fun j hj => by rw [choose_symm (show j ≤ n by omega)]
```

1. `rw [← vandermonde n n n]`：`vandermonde n n n` 說 `Σ C(n,k)·C(n, n−k) = C(n + n, n)`。用 `←` 由右往左改寫，把目標右邊的 `choose (n + n) n` 換成那個和式。目標變成：
   `Σ C(n,k)·C(n,k) = Σ C(n,k)·C(n, n−k)`。
2. `sumN_congr fun j hj => …`：兩個和的範圍相同，只要逐項證明 `C(n,j)·C(n,j) = C(n,j)·C(n, n−j)`，其中 `hj : j < n + 1`。
3. `rw [choose_symm (show j ≤ n by omega)]`：`choose_symm` 需要前提 `j ≤ n`，由 `hj` 用 `omega` 得到。它把目標裡**所有**的 `choose n j` 換成 `choose n (n - j)`，兩邊都變成 `C(n, n−j)·C(n, n−j)`，`rw` 最後自動用 `rfl` 結束。

### 定理：`Binomial.central_le_four_pow`

- **Lean 敘述**：

```lean
/-- **`C(2n, n) ≤ 4ⁿ`**。 -/
theorem central_le_four_pow (n : Nat) : choose (n + n) n ≤ 4 ^ n := by
```

- **白話翻譯**：對任意自然數 `n`，`C(2n, n) ≤ 4ⁿ`。
- **證明思路**：`C(2n, n)` 是 `Σ_{k=0}^{2n} C(2n, k)` 的其中一項，所以不超過總和 `2^{2n} = (2²)ⁿ = 4ⁿ`。需要一個小引理 `le_sumN`：「單一項 ≤ 和」。
- **Lean 證明逐段解說**：

先看輔助引理：

```lean
theorem le_sumN (f : Nat → Nat) {j m : Nat} (h : j < m) : f j ≤ sumN f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    show f j ≤ sumN f m + f m
    rcases Nat.lt_or_ge j m with h' | h'
    · have := ih h'; omega
    · rw [show j = m by omega]; omega
```

對 `m` 歸納。`m = 0` 時前提 `j < 0` 不可能，`omega` 直接推出矛盾。`m + 1` 時和是 `sumN f m + f m`：若 `j < m`，由歸納假設 `f j ≤ sumN f m`，再加上 `f m ≥ 0`；若 `j ≥ m`，配合 `j < m + 1` 得 `j = m`，那 `f m ≤ sumN f m + f m` 顯然成立。自然數都 `≥ 0`，所以 `omega` 處理得了。

主定理：

```lean
  have h := le_sumN (choose (n + n)) (show n < n + n + 1 by omega)
  rw [sum_choose_nat, show n + n = 2 * n by omega, Nat.pow_mul] at h
  rw [show n + n = 2 * n by omega]; exact h
```

1. `have h := le_sumN (choose (n + n)) …`：取 `f = choose (n + n)`、`j = n`、`m = n + n + 1`，得到 `h : C(n+n, n) ≤ Σ_{k<n+n+1} C(n+n, k)`。
2. `rw [...] at h`：只改寫假設 `h`。
   - `sum_choose_nat` 把和換成 `2 ^ (n + n)`；
   - `n + n = 2 * n` 把所有 `n + n` 換掉；
   - `Nat.pow_mul`（`a ^ (m * n) = (a ^ m) ^ n`）把 `2 ^ (2 * n)` 變成 `(2 ^ 2) ^ n`。
   此時 `h : choose (2 * n) n ≤ (2 ^ 2) ^ n`。
3. 目標也把 `n + n` 換成 `2 * n`，變成 `choose (2 * n) n ≤ 4 ^ n`。`exact h` 能通過，是因為 `2 ^ 2` 在計算上就等於 `4`，Lean 檢查型別時會自動算出來。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `le_sumN` | 若 `j < m`，則 `f j ≤ Σ_{i<m} f i`（自然數） | 對 `m` 歸納，分 `j < m` 與 `j = m` 兩種情況，用 `omega` |

## 本章值得注意的 Lean 寫法

- **`rw [...] at h`**：在假設 `h` 上改寫，而不是在目標上。
- **`rcases Nat.lt_or_ge j m with h' | h'`**：`Nat.lt_or_ge j m : j < m ∨ j ≥ m`，`rcases … with h' | h'` 把「或」拆成兩個分支。
- **`have := ih h'; omega`**：`have :=` 不給名字時，新假設叫 `this`；`omega` 會自動使用目前所有的假設。
- **`exact h` 依賴「定義上相等」**：`(2 ^ 2) ^ n` 與 `4 ^ n` 字面上不同，但 `2 ^ 2` 可以直接計算成 `4`，所以型別檢查器接受。
- **`rw` 會改寫所有相同的出現位置**：在 `sum_choose_sq` 中，`rw [choose_symm …]` 同時改了等號兩邊的 `choose n j`，這正是證明能一行結束的原因。

## 小結

本章是 Vandermonde 恆等式的直接應用：平方和公式 `Σ C(n, k)² = C(2n, n)` 與粗略上界 `C(2n, n) ≤ 4ⁿ`。下一章第 43 章（`BinomUnimodal`）匯入本模組，繼續研究二項式係數在一列中「先增後減」的形狀。
