# 第 70 章　ExpGrowth：指數成長勝過任何多項式

> 原始檔：`Minilib/ExpGrowth.lean`（約 61 行）　依賴：`AMGM`（第 69 章）　新增公理：無

## 本章重點

這一章證明「**指數函數長得比任何多項式都快**」：對每個自然數 `n` 和每個正數 `ε`，只要 `x` 夠大，就有 `xⁿ ≤ ε · eˣ`（招牌定理 `npow_le_eps_exp`）。換句話說 `xⁿ / eˣ → 0`（`x → ∞`）。證明只用到一個簡單觀察：`eˣ` 的冪級數展開裡，任何單獨一項 `xᵐ/m!` 都不超過整個和（`expTerm_le_exp`）。本章依賴第 69 章只是為了借用 `npow_pos`（正數的冪為正）。這個結果之後被第 185 章（`LogGrowth`）拿來證明「對數長得比線性慢」（`x` 夠大時 `log x ≤ ε x`），`expTerm_le_exp` 也被第 195 章（`EBounds`）用來估計 `n!`。

## 數學背景

在微積分課常聽到：「`x → ∞` 時，`eˣ` 比 `x¹⁰⁰` 大得多」。雖然在 `x = 10` 時 `x¹⁰⁰ = 10¹⁰⁰` 遠大於 `e¹⁰ ≈ 22026`，但 `x` 夠大以後 `eˣ` 終究會贏，而且贏很多——即使在 `eˣ` 前面乘一個很小的 `ε`，也一樣贏。

**證明想法**：`eˣ = 1 + x + x²/2! + x³/3! + ⋯`。當 `x ≥ 0` 時每一項都非負，所以

```
eˣ ≥ xⁿ⁺¹ / (n+1)!       （只留下第 n+1 項）
```

於是

```
ε · eˣ ≥ ε · xⁿ⁺¹ / (n+1)! = xⁿ · ( ε · x / (n+1)! )
```

括號裡的 `ε x / (n+1)!` 只要 `x ≥ (n+1)!/ε` 就 `≥ 1`，此時 `ε eˣ ≥ xⁿ`。所以取 `M = (n+1)!/ε` 即可。

關鍵：拿「比 `n` 多一次」的那一項來比，多出來的那個 `x` 就能吃掉常數 `(n+1)!/ε`。

## 定義與符號

本章沒有新定義。沿用第 18 章（`Series`）的：

```lean
noncomputable def expTerm (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => expTerm x n * x * inv (natCast n + 1)
```

- `expTerm x n` 就是冪級數的第 `n` 項 `xⁿ / n!`，但它是**遞迴**定義的：第 0 項是 1，第 `n+1` 項 = 第 `n` 項 × `x` ÷ `(n+1)`。這樣定義可以避免另外定義階乘。
- `exp x` 定義為級數 `Σ expTerm x n` 的和；`hasSum_exp x : HasSum (expTerm x) (exp x)` 說部分和收斂到 `exp x`。
- `HasSum u S`：部分和數列 `partialSum u` 收斂到 `S`。

另外 `npow x n`（`xⁿ`）來自第 3 章，`npow_pos` 來自第 69 章。

## 招牌定理精講

### 定理：`Minilib.Log.expTerm_le_exp`

- **Lean 敘述**：

```lean
theorem expTerm_le_exp {x : Real} (hx : 0 ≤ x) (n : Nat) : expTerm x n ≤ exp x := by
```

- **白話翻譯**：若 `x ≥ 0`，則 `eˣ` 冪級數的任何單獨一項 `xⁿ/n!` 都不超過 `eˣ`。

- **證明思路**：項都非負 ⇒ 部分和遞增 ⇒ 每個部分和 ≤ 極限 `eˣ`。而第 `n` 項 ≤ 前 `n+1` 項的和（因為前 `n` 項的和非負）。

- **Lean 證明逐段解說**：

```lean
  have h := le_lim_of_mono (partialSum_mono (expTerm_nonneg hx)) (hasSum_exp x) (n + 1)
  have := partialSum_nonneg (expTerm_nonneg hx) n
  have : partialSum (expTerm x) (n + 1) = partialSum (expTerm x) n + expTerm x n := rfl
  grind
```

- `le_lim_of_mono`（第 18 章）：遞增數列的每一項都 ≤ 它的極限。這裡數列是部分和，`partialSum_mono` 由「每項非負」給出遞增性；極限由 `hasSum_exp` 給出。結果 `h : S_{n+1} ≤ exp x`。
- 第二行：前 `n` 項的部分和 `S_n ≥ 0`。
- 第三行：`S_{n+1} = S_n + xⁿ/n!`，這是 `partialSum` 的定義，所以用 `rfl`（定義上相等）就能證。
- `grind`：`xⁿ/n! = S_{n+1} − S_n ≤ S_{n+1} ≤ exp x`。

### 定理：`Minilib.Log.npow_le_eps_exp`

- **Lean 敘述**：

```lean
theorem npow_le_eps_exp (n : Nat) {ε : Real} (hε : 0 < ε) :
    ∃ M, ∀ x, M ≤ x → npow x n ≤ ε * exp x := by
```

- **白話翻譯**：`n` 是任意自然數，`ε` 是任意正數。結論：存在門檻 `M`，使得所有 `x ≥ M` 都滿足 `xⁿ ≤ ε · eˣ`。

- **證明思路**：令 `k = 1/(n+1)!`（在程式碼裡是 `expTerm 1 (n + 1)`），取 `M = 1/(ε k)`。若 `x ≥ M`，則 `ε k x ≥ 1`；又 `eˣ ≥ xⁿ⁺¹ k`，所以 `ε eˣ ≥ xⁿ · (ε k x) ≥ xⁿ`。

- **Lean 證明逐段解說**：

```lean
  have hk := expTerm_one_pos (n + 1)
  have hek : 0 < ε * expTerm 1 (n + 1) := mul_pos hε hk
  refine ⟨inv (ε * expTerm 1 (n + 1)), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos hek) hx
  have hi : ε * expTerm 1 (n + 1) * inv (ε * expTerm 1 (n + 1)) = 1 := mul_inv_cancel _ (fun e => hek.2 e.symm)
```

先準備 `k > 0`（`expTerm_one_pos`）與 `ε k > 0`。用 `refine ⟨M, fun x hx => ?_⟩` 交出門檻 `M = 1/(εk)`，並開始證明「對 `x ≥ M` …」。因為 `M > 0`，`x > 0`（`hx0`）。`hi` 是 `(εk)·(1/(εk)) = 1`。

```lean
  -- `ε k x ≥ 1`
  have h1 := mul_le_mul_right hx (le_of_lt hek)
  have h2 := expTerm_le_exp (le_of_lt hx0) (n + 1)
  rw [expTerm_eq] at h2
  have h3 := mul_le_mul_right h2 (le_of_lt hε)
```

- `h1`：`x ≥ M` 兩邊乘 `εk`：`M·εk ≤ x·εk`，配合 `hi` 就是 `1 ≤ εkx`。
- `h2`：`expTerm x (n+1) ≤ exp x`；用 `expTerm_eq` 改寫左邊為 `xⁿ⁺¹ · k`。
- `h3`：兩邊再乘 `ε`：`xⁿ⁺¹ k ε ≤ eˣ ε`。

```lean
  have hp := npow_pos hx0 n
  -- `xⁿ ≤ xⁿ · (ε k x)`
  have h4 := mul_le_mul_right (show 1 ≤ ε * expTerm 1 (n + 1) * x by grind) (le_of_lt hp)
  have e : npow x (n + 1) = npow x n * x := rfl
  rw [e] at h3; grind
```

- `hp`：`xⁿ > 0`（借用第 69 章的 `npow_pos`）。
- `h4`：`1 ≤ εkx` 兩邊乘 `xⁿ`：`xⁿ ≤ εkx · xⁿ`。
- `e`：`xⁿ⁺¹ = xⁿ · x`（`npow` 的定義，`rfl`）。
- 最後 `grind` 把 `xⁿ ≤ εkx·xⁿ = (xⁿ·x)·k·ε ≤ eˣ·ε` 串起來。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `expTerm_eq` | `xⁿ/n! = xⁿ · (1/n!)`，即 `expTerm x n = npow x n * expTerm 1 n` | 對 `n` 歸納；歸納步驟用 `show` 展開兩邊的遞迴定義後 `rw [ih]; grind` |
| `expTerm_one_pos` | `1/n! > 0` | 對 `n` 歸納，每步是正數相乘再乘正的倒數 |

`expTerm_eq` 的基底情況有個小細節：`npow x 0` 的定義是 `One.one`，要先用 `show (One.one : Real) = 1 from rfl` 把它認成數字 `1`，`one_mul` 才能用。

## 本章值得注意的 Lean 寫法

- **`refine ⟨M, fun x hx => ?_⟩`**：證明「存在 `M` 使得對所有 `x` …」時，先給出 `M`，再用 `fun x hx => ?_` 引入 `x` 與假設 `hx`，`?_` 留下剩餘目標。
- **`rfl` 證明定義上的等式**：`partialSum (expTerm x) (n + 1) = partialSum (expTerm x) n + expTerm x n` 和 `npow x (n + 1) = npow x n * x` 都是遞迴定義的直接展開，`rfl` 即可。
- **`show (One.one : Real) = 1 from rfl`**：`show P from h` 是「用 `h` 證明 `P`」的另一種寫法，這裡拿來產生一個可以改寫用的等式。
- **`show 1 ≤ … by grind`**（放在引數位置）：當場證明一個小事實並直接傳進 `mul_le_mul_right`。

## 小結

本章用「單項 ≤ 整個級數」這個簡單估計，證明了 `xⁿ = o(eˣ)`：任何多項式最後都會被指數函數（乘上任意小的正數後）超越。`import Minilib.ExpGrowth` 的模組是第 71 章（`ExpPowBound`）、第 185 章（`LogGrowth`，用 `npow_le_eps_exp 1` 證明 `x` 夠大時 `log x ≤ ε·x`）與第 195 章（`EBounds`，用 `expTerm_le_exp` 得到 `nⁿ/n! ≤ eⁿ`）。
