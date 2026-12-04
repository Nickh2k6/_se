# 第 43 章　BinomUnimodal：二項式係數的單峰性

> 原始檔：`Minilib/BinomUnimodal.lean`（約 70 行）　依賴：`CentralBinom`（第 42 章）　新增公理：無

## 本章重點

本章證明 Pascal 三角形每一列都是「**先遞增、再遞減**」的形狀，這種性質叫做**單峰性**（unimodality：數列只有一個山峰）。具體成果有三個：

1. `choose_le_succ`：在一列的前半段，係數往右會變大：`2k + 1 ≤ m ⇒ C(m, k) ≤ C(m, k + 1)`。
2. **`choose_le_central`**：第 `2n` 列裡，正中間的 `C(2n, n)` 最大。
3. **`four_pow_le_central`**：`4ⁿ ≤ (2n + 1)·C(2n, n)`。

結合上一章的 `C(2n, n) ≤ 4ⁿ`，就把中央二項式係數夾在 `4ⁿ / (2n + 1)` 與 `4ⁿ` 之間——這是之後估計 Catalan 數與質數分布的基本工具。

## 數學背景

### 單峰性

看 Pascal 三角形第 6 列：`1, 6, 15, 20, 15, 6, 1`，先增後減，最大值在中間。第 5 列：`1, 5, 10, 10, 5, 1`，中間兩個並列最大。

為什麼會這樣？紙筆上常用比值 `C(m, k+1) / C(m, k) = (m − k)/(k + 1)`，它 `≥ 1` 恰好當 `2k + 1 ≤ m`。但這要用到除法，在自然數裡很麻煩。本章改用**只靠 Pascal 法則的歸納法**：

**引理**：若 `2k + 1 ≤ m`，則 `C(m, k) ≤ C(m, k + 1)`。

對 `m` 歸納：

- `k = 0`：`C(m+1, 0) = 1 ≤ C(m+1, 1) = m + 1`。
- `k = j + 1`：條件是 `2j + 3 ≤ m + 1`。用 Pascal 法則：
  - `C(m+1, j+1) = C(m, j) + C(m, j+1)`
  - `C(m+1, j+2) = C(m, j+1) + C(m, j+2)`

  由歸納假設 `C(m, j) ≤ C(m, j+1)`。
  - 若還有 `2j + 3 ≤ m`，歸納假設再給出 `C(m, j+1) ≤ C(m, j+2)`，兩式相加即可。
  - 否則 `m = 2j + 2`，此時 `m + 1 = 2j + 3` 是奇數，`j + 1` 和 `j + 2` 剛好是對稱的兩個中間位置，由對稱性 `C(m+1, j+1) = C(m+1, j+2)`，直接成立。

### 中央最大

有了引理，從 `k` 一路往中間走，每一步都不會變小，所以 `C(2n, k) ≤ C(2n, n)`。若 `k` 在右半邊，先用對稱性 `C(2n, k) = C(2n, 2n − k)` 搬到左半邊；若 `k > 2n`，則 `C(2n, k) = 0`。

### 下界 `4ⁿ ≤ (2n + 1)·C(2n, n)`

`4ⁿ = Σ_{k=0}^{2n} C(2n, k)`，共 `2n + 1` 項，每一項都 `≤ C(2n, n)`，所以總和 `≤ (2n + 1)·C(2n, n)`。

## 定義與符號

本章沒有新定義，沿用第 6 章（`Binomial`）的 `choose`、第 22 章（`ChooseIdent`）的 `sumN`。用到的外部結果：

- `choose_succ_succ`：Pascal 法則 `C(n+1, k+1) = C(n, k) + C(n, k+1)`。
- `choose_zero_right`：`C(n, 0) = 1`。
- `choose_symm`：`k ≤ n → C(n, k) = C(n, n − k)`。
- `choose_eq_zero_of_lt`：`n < k → C(n, k) = 0`。
- `sum_choose_nat`（第 22 章）：`Σ_{k≤n} C(n, k) = 2ⁿ`。

## 招牌定理精講

### 定理：`Binomial.choose_le_succ`

- **Lean 敘述**：

```lean
theorem choose_le_succ : ∀ m k, 2 * k + 1 ≤ m → choose m k ≤ choose m (k + 1)
```

- **白話翻譯**：對所有自然數 `m`、`k`，若 `2k + 1 ≤ m`（也就是 `k` 嚴格在第 `m` 列的左半邊），則 `C(m, k) ≤ C(m, k + 1)`。
- **證明思路**：見「數學背景」的歸納法；三個模式匹配分支分別是 `m = 0`（前提不可能）、`k = 0`、`k = j + 1`。
- **Lean 證明逐段解說**：

```lean
  | 0, _, h => absurd h (by omega)
```

`m = 0` 時前提 `2k + 1 ≤ 0` 不可能成立。`absurd h p` 的意思是：`h` 和 `p : ¬(…)` 互相矛盾，所以什麼都能推出。`by omega` 證明了 `¬(2k + 1 ≤ 0)`。

```lean
  | m + 1, 0, _ => by
    rw [choose_zero_right, choose_succ_succ, choose_zero_right]; omega
```

`k = 0`：目標 `C(m+1, 0) ≤ C(m+1, 1)`。改寫後變成 `1 ≤ C(m, 0) + C(m, 1) = 1 + C(m, 1)`，`omega` 搞定。

```lean
  | m + 1, j + 1, h => by
    rw [choose_succ_succ m j, choose_succ_succ m (j + 1)]
    have h1 := choose_le_succ m j (by omega)
    rcases Nat.lt_or_ge (2 * j + 3) (m + 1) with h' | h'
    · have h2 := choose_le_succ m (j + 1) (by omega); omega
```

- 兩次 Pascal 法則把目標變成 `C(m,j) + C(m,j+1) ≤ C(m,j+1) + C(m,j+2)`。這裡給 `choose_succ_succ` 明確的參數 `m j`、`m (j + 1)`，指定要拆哪一個。
- `h1`：歸納假設（遞迴呼叫 `choose_le_succ m j`），`C(m, j) ≤ C(m, j+1)`。前提 `2j + 1 ≤ m` 由 `h : 2(j+1) + 1 ≤ m + 1` 經 `omega` 得到。
- 分兩種情況：若 `2j + 3 < m + 1`，再呼叫一次歸納假設得到 `h2 : C(m, j+1) ≤ C(m, j+2)`，`omega` 把 `h1`、`h2` 相加。

```lean
    · -- `m = 2j + 2`：`C(m + 1, j + 1) = C(m + 1, j + 2)`（對稱）
      have hm : m = 2 * j + 2 := by omega
      have hs := choose_symm (n := m + 1) (k := j + 1) (by omega)
      rw [show m + 1 - (j + 1) = j + 2 by omega, choose_succ_succ, choose_succ_succ] at hs
      omega
```

- 另一種情況 `m = 2j + 2`（由 `h` 與 `h'` 用 `omega` 得出）。
- `hs`：對稱性 `C(m+1, j+1) = C(m+1, (m+1) − (j+1))`。`(n := m + 1) (k := j + 1)` 是具名參數，指定 `choose_symm` 裡的 `n`、`k`。
- 在 `hs` 上改寫：`(m+1) − (j+1) = j + 2`（因為 `m = 2j + 2`），再把兩邊用 Pascal 法則展開，`hs` 變成 `C(m,j) + C(m,j+1) = C(m,j+1) + C(m,j+2)`。這正好就是目標（等號 ⇒ `≤`），`omega` 把它用上。

### 定理：`Binomial.choose_le_central`

- **Lean 敘述**：

```lean
/-- **中央係數最大**：`C(2n, k) ≤ C(2n, n)`。 -/
theorem choose_le_central (n k : Nat) : choose (n + n) k ≤ choose (n + n) n := by
```

- **白話翻譯**：對任意 `n`、`k`，第 `2n` 列的第 `k` 個係數不超過中間的 `C(2n, n)`。
- **證明思路**：先證輔助引理 `choose_le_central_aux`：「距離中間 `d` 格的左側係數 `C(2n, n − d)` ≤ `C(2n, n)`」，對 `d` 歸納，每一步用一次 `choose_le_succ`。然後主定理分三種情況：`k ≤ n`（左半邊）、`n < k ≤ 2n`（右半邊，用對稱性）、`k > 2n`（係數為 0）。
- **Lean 證明逐段解說**：

輔助引理：

```lean
theorem choose_le_central_aux (n : Nat) : ∀ d, d ≤ n → choose (n + n) (n - d) ≤ choose (n + n) n
  | 0, _ => by rw [Nat.sub_zero]; exact Nat.le_refl _
  | d + 1, h => by
    have ih := choose_le_central_aux n d (by omega)
    have := choose_le_succ (n + n) (n - (d + 1)) (by omega)
    rw [show n - (d + 1) + 1 = n - d by omega] at this
    omega
```

- `d = 0`：`C(2n, n − 0) ≤ C(2n, n)`，`n − 0 = n` 後用 `Nat.le_refl`（`x ≤ x`）。
- `d + 1`：`ih` 是 `C(2n, n−d) ≤ C(2n, n)`；`choose_le_succ` 給出 `C(2n, n−d−1) ≤ C(2n, n−d−1+1)`，前提 `2(n−d−1) + 1 ≤ 2n` 由 `omega` 證明。把 `n − (d+1) + 1` 改寫成 `n − d` 後，兩個不等式用 `omega` 串起來。

主定理：

```lean
  rcases Nat.lt_or_ge n k with h | h
  · rcases Nat.lt_or_ge (n + n) k with h' | h'
    · rw [choose_eq_zero_of_lt h']; exact Nat.zero_le _
    · rw [choose_symm h']
      have := choose_le_central_aux n (k - n) (by omega)
      rwa [show n - (k - n) = n + n - k by omega] at this
  · have := choose_le_central_aux n (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at this
```

- 外層 `rcases`：`n < k` 或 `k ≤ n`。
- `n < k` 且 `2n < k`：`choose_eq_zero_of_lt` 把左邊變成 0，`0 ≤ 任何數`（`Nat.zero_le`）。
- `n < k ≤ 2n`：`choose_symm h'` 把 `C(2n, k)` 換成 `C(2n, 2n − k)`；再用輔助引理取 `d = k − n`，此時 `n − (k − n) = 2n − k`，正是我們要的位置。`rwa` = 「`rw` 之後用 `assumption`（在現有假設裡找一個剛好符合目標的）」。
- `k ≤ n`：輔助引理取 `d = n − k`，`n − (n − k) = k`。

### 定理：`Binomial.four_pow_le_central`

- **Lean 敘述**：

```lean
/-- **`4ⁿ ≤ (2n + 1)·C(2n, n)`**。 -/
theorem four_pow_le_central (n : Nat) : 4 ^ n ≤ (n + n + 1) * choose (n + n) n := by
```

- **白話翻譯**：對任意 `n`，`4ⁿ` 不超過 `(2n + 1)` 倍的中央二項式係數。
- **證明思路**：`4ⁿ = 2^{2n} = Σ_{k=0}^{2n} C(2n, k)`；和有 `2n + 1` 項，每項 `≤ C(2n, n)`。需要輔助引理 `sumN_le_mul`：「`m` 項、每項 `≤ M` 的和 `≤ m·M`」。
- **Lean 證明逐段解說**：

```lean
theorem sumN_le_mul {f : Nat → Nat} {M : Nat} : ∀ m, (∀ j, j < m → f j ≤ M) → sumN f m ≤ m * M
  | 0, _ => Nat.zero_le _
  | m + 1, h => by
    show sumN f m + f m ≤ (m + 1) * M
    have := sumN_le_mul m (fun j hj => h j (by omega)); have := h m (by omega)
    rw [Nat.succ_mul]; omega
```

對 `m` 遞迴：前 `m` 項和 `≤ m·M`（歸納假設），第 `m` 項 `≤ M`，而 `(m + 1)·M = m·M + M`（`Nat.succ_mul`），相加即得。

主定理：

```lean
  have h := sumN_le_mul (f := choose (n + n)) (M := choose (n + n) n) (n + n + 1)
    (fun j _ => choose_le_central n j)
  rw [sum_choose_nat] at h
  rw [show (4 : Nat) ^ n = 2 ^ (n + n) by rw [show n + n = 2 * n by omega, Nat.pow_mul]]
  exact h
```

1. `h`：把 `sumN_le_mul` 套到 `f = C(2n, ·)`、`M = C(2n, n)`、`m = 2n + 1`，每項上界由 `choose_le_central` 提供。得到 `Σ_{k<2n+1} C(2n, k) ≤ (2n + 1)·C(2n, n)`。
2. `sum_choose_nat` 把 `h` 左邊換成 `2 ^ (n + n)`。
3. 把目標的 `4 ^ n` 換成 `2 ^ (n + n)`：內層 `by` 證明 `4 ^ n = 2 ^ (n + n)`，做法是改寫成 `(2 ^ 2) ^ n`（`Nat.pow_mul`），而 `2 ^ 2` 計算後就是 `4`，`rw` 自動以 `rfl` 收尾。
4. 現在目標與 `h` 完全一樣，`exact h`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `choose_le_central_aux` | `d ≤ n ⇒ C(2n, n − d) ≤ C(2n, n)` | 對 `d` 遞迴，每步用一次 `choose_le_succ` |
| `sumN_le_mul` | 每項 `≤ M` 的 `m` 項和 `≤ m·M` | 對 `m` 遞迴，`Nat.succ_mul` 後 `omega` |

## 本章值得注意的 Lean 寫法

- **`absurd h (by omega)`**：`absurd : a → ¬a → b`，從矛盾推出任何結論，常用來處理「前提不可能成立」的分支。
- **具名參數 `choose_symm (n := m + 1) (k := j + 1)`**、**`sumN_le_mul (f := …) (M := …)`**：直接指定隱式參數（大括號 `{}` 裡的參數）的值。
- **`rwa [...] at this`**：`rw … at this` 後接 `assumption`，一步結束。
- **模式匹配中的遞迴呼叫就是歸納假設**：`choose_le_succ m j`、`choose_le_succ m (j + 1)` 都是在 `m + 1` 的分支裡呼叫 `m` 的版本；同一分支可以用好幾次。
- **`omega` 與含 `choose` 的式子**：`omega` 把 `choose m j` 等當成不透明的自然數變數，因此能處理「兩個不等式相加」「等式推出不等式」這類線性推理。

## 小結

本章只靠 Pascal 法則與對稱性證明了二項式係數的單峰性，進而得到中央係數最大、以及下界 `4ⁿ ≤ (2n + 1)·C(2n, n)`。與第 42 章的上界合起來，`C(2n, n)` 被夾在 `4ⁿ/(2n+1)` 與 `4ⁿ` 之間。第 44 章（`Catalan`）匯入本模組，用來研究 Catalan 數。
