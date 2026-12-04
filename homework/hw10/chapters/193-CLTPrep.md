# 第 193 章　CLTPrep：中央極限定理的準備工作

> 原始檔：`Minilib/CLTPrep.lean`（約 163 行）　依賴：`LocalLimit`（第 192 章）、`Sqrt`（第 15 章）、`LatticeRiemann`（第 138 章）、`GroupOrder`（第 38 章）、`DoubleSeries`（第 88 章）　新增公理：無（本層零公理）

## 本章重點

上一章證明了「二項機率的對數 ≈ 常態密度的對數」。要推到**中央極限定理**（下一章，第 194 章 `CLT`：`P(a < (Sₙ − np)/σ ≤ b) → ∫ₐᵇ φ`），還需要三塊拼圖，本章把它們備齊：

1. **`binom_eq_phi`**：把二項機率寫成「格距 × 常態密度 × 修正因子」：`P = h · φ(xₖ) · e^{η/2}`，其中 `η` 就是局部極限定理控制的誤差。
2. **`lattice_block`**：標準化後的格點 `xₖ = c + k·h` 落在區間 `(a, b]` 的那些 `k`，恰好是連續的一段 `k₀, k₀+1, …, k₀+m`。
3. **`indicator_sum`**：「對所有 `k` 加總、但只算滿足條件的項」等於「只對那一段連續的 `k` 加總」。

另外還定義了**標準常態密度** `phi`，並證明 `llt_xsq`：上一章的 `d·(d/(np) + d/(nq))` 正好等於 `x²`。

## 數學背景

### 標準常態密度

標準常態分布（standard normal distribution）的機率密度函式是

```
φ(x) = e^{−x²/2} / √(2π)
```

它是鐘形曲線，曲線下總面積為 1。中央極限定理說：很多獨立隨機變數加起來、再標準化後，分布會接近這條曲線。

### 標準化

設 `Sₙ` 是 `n` 次丟硬幣中正面的次數，平均 `np`、變異數 `npq`，標準差 `σ = √(npq)`。**標準化**（standardize）就是把 `k` 換成

```
xₖ = (k − np)/σ
```

意思是「`k` 離平均值幾個標準差」。相鄰兩個 `k` 對應的 `xₖ` 相差 `h = 1/σ`，所以 `xₖ = c + k·h`（`c = −np/σ`）是一排間距為 `h` 的**格點**（lattice points）。

### 從局部極限定理到 Riemann 和

上一章說 `2 log P(k) ≈ −log(2π) − log(npq) − x²`（注意 `d²/(npq) = x²`）。指數化：

```
P(k) ≈ (1/σ) · e^{−x²/2}/√(2π) = h · φ(xₖ)
```

所以

```
P(a < xₖ ≤ b) = Σ_{a < xₖ ≤ b} P(k) ≈ Σ_{a < xₖ ≤ b} h · φ(xₖ)
```

右邊正是 `φ` 在 `[a, b]` 上、格距 `h` 的 **Riemann 和**（Riemann sum，用小長方形面積和來近似積分）。`n → ∞` 時 `h → 0`，Riemann 和 → `∫ₐᵇ φ`（第 138 章 `LatticeRiemann` 的 `lattice_riemann`）。

本章就是為這個論證準備精確的等式：

- 「≈」要寫成「`=` 乘上一個修正因子 `e^{η/2}`」，這樣誤差可以精確控制 → `binom_eq_phi`。
- 「`Σ_{a < xₖ ≤ b}`」要變成「從 `k₀` 開始連續 `m+1` 項」的和，才能套用 Riemann 和定理 → `lattice_block`、`indicator_sum`。

## 定義與符號

### 標準常態密度 `phi`

```lean
/-- 標準常態密度 `φ(x) = e^{−x²/2}/√(2π)`。 -/
noncomputable def phi (x : Real) : Real := exp (-(x * x) * inv (1 + 1)) * inv (Real.sqrt (pi + pi))
```

- `exp (-(x * x) * inv (1 + 1))` 就是 `e^{−x²/2}`。
- `inv (Real.sqrt (pi + pi))` 就是 `1/√(2π)`；`pi` 來自第 65 章（`Pi`），`Real.sqrt` 來自第 15 章（`Sqrt`）。

### 沿用的符號

- `Integral.lat c h k0 i`（第 138 章）：格點 `c + (k₀ + i)·h`。
  ```lean
  noncomputable def lat (c h : Real) (k0 i : Nat) : Real := c + natCast (k0 + i) * h
  ```
- `partialSum u n`（第 18 章 `Series`）：前 `n` 項和 `u 0 + u 1 + … + u (n−1)`。
- `FiniteGroup.exists_least`（第 38 章 `GroupOrder`）：若某個自然數 `n` 滿足性質 `P`，則存在**最小**的 `d` 滿足 `P`（良序原理，well-ordering principle）：
  ```lean
  theorem exists_least {P : Nat → Prop} : ∀ n, P n → ∃ d, P d ∧ ∀ k, k < d → ¬ P k
  ```

### `attribute [local instance] Classical.propDecidable`

本章寫了 `if cond k then 1 else 0`，而 `cond k` 是任意命題。Lean 的 `if` 需要知道條件「可判定」（decidable，能用程式算出真假）。這一行宣告在本檔案內，**任何命題都視為可判定**（用古典邏輯的排中律）。`local` 表示只在本檔有效。

## 招牌定理精講

### 定理：`Minilib.Log.binom_eq_phi`

- **Lean 敘述**：
  ```lean
  theorem binom_eq_phi {P N p q x : Real} (hP : 0 < P) (hN : 0 < N) (hp : 0 < p) (hq : 0 < q) :
      P = inv (Real.sqrt (N * p * q)) * phi x
        * exp (((1 + 1) * log P + log (pi + pi) + log N + log p + log q + x * x) * inv (1 + 1)) := by
  ```
- **白話翻譯**：
  - `P, N, p, q` 都是正實數，`x` 是任意實數。（`P` 之後會代入二項機率，`N` 代入 `n`。）
  - 令 `η = 2 log P + log(2π) + log N + log p + log q + x²`。
  - 結論：`P = (1/√(Npq)) · φ(x) · e^{η/2}`。
  - 注意這是**恆等式**，對任何正數 `P` 都對！意義在於：局部極限定理說 `η → 0`，所以 `e^{η/2} → 1`，於是 `P ≈ h · φ(x)`。
- **證明思路**：兩邊都是正數，所以只要證兩邊的 `log` 相等。右邊取 `log`：
  ```
  log(1/√(Npq)) + log(e^{−x²/2}) + log(1/√(2π)) + η/2
  = −(1/2) log(Npq) − x²/2 − (1/2) log(2π) + (1/2)(2 log P + log(2π) + log N + log p + log q + x²)
  = log P
  ```
  一切都抵消了。
- **Lean 證明逐段解說**：

**第一段：收集正數與 `log` 的小事實。**

```lean
  have hpi : 0 < pi + pi := by have := pi_pos; grind
  have hNpq : 0 < N * p * q := mul_pos (mul_pos hN hp) hq
  have s1 := phi_pos.sqrt_pos_of hNpq
  have s2 := phi_pos.sqrt_pos_of hpi
  have l1 := log_sqrt hNpq; have l2 := log_sqrt hpi
  have lN : log (N * p * q) = log N + log p + log q := by rw [log_mul (mul_pos hN hp) hq, log_mul hN hp]
```

- `s1`、`s2`：`√(Npq) > 0`、`√(2π) > 0`。`phi_pos.sqrt_pos_of` 是 `phi_pos` 定理用 `where` 附帶的輔助引理（見下表）。
- `l1`、`l2`：`log √X + log √X = log X`，即 `log √X = (1/2) log X`（`log_sqrt`）。
- `lN`：`log(Npq) = log N + log p + log q`。

**第二段：兩邊的 `log` 相等。**

```lean
  have key : log P = log (inv (Real.sqrt (N * p * q)) * phi x
      * exp (((1 + 1) * log P + log (pi + pi) + log N + log p + log q + x * x) * inv (1 + 1))) := by
    unfold phi
    rw [log_mul (mul_pos (inv_pos s1) (mul_pos (exp_pos _) (inv_pos s2))) (exp_pos _),
      log_mul (inv_pos s1) (mul_pos (exp_pos _) (inv_pos s2)), log_mul (exp_pos _) (inv_pos s2),
      log_inv s1, log_inv s2, log_exp, log_exp]
    have h1 := two_inv_half (log (Real.sqrt (N * p * q)))
    have h3 := two_inv_half ((1 + 1) * log P + log (pi + pi) + log N + log p + log q + x * x)
    have h4 := two_inv_half (-(x * x))
    grind
```

- `unfold phi` 展開 `φ` 的定義。
- 一連串 `rw`：三次 `log_mul`（乘積的 `log` = `log` 的和），兩次 `log_inv`（`log(1/y) = −log y`），兩次 `log_exp`（`log(e^z) = z`）。
- `two_inv_half y`：`y/2 + y/2 = y`。因為 `grind` 不會處理 `inv (1 + 1)`，所以作者把需要的「一半加一半等於全部」事先準備好，`grind` 就能做線性組合。

**第三段：從 `log` 相等回到數值相等。**

```lean
  have := congrArg exp key
  rw [exp_log hP, exp_log hR] at this
  exact this
```

`congrArg exp key`：等式兩邊同時套上 `exp`，得到 `exp (log P) = exp (log 右邊)`。再用 `exp_log`（正數 `y` 有 `e^{log y} = y`）化簡兩邊。

### 定理：`Minilib.Log.lattice_block`

- **Lean 敘述**：
  ```lean
  theorem lattice_block {c h a b : Real} (hh : 0 < h) (hab : h ≤ b - a) {n : Nat} (h0 : c ≤ a)
      (hn : b < c + natCast n * h) :
      ∃ k0 m, k0 + m + 1 ≤ n ∧ a < Integral.lat c h k0 0 ∧ Integral.lat c h k0 0 ≤ a + h ∧
        Integral.lat c h k0 m ≤ b ∧ b < Integral.lat c h k0 (m + 1) ∧
        ∀ k, (a < c + natCast k * h ∧ c + natCast k * h ≤ b) ↔ (k0 ≤ k ∧ k ≤ k0 + m) := by
  ```
- **白話翻譯**：
  - 格點 `c + k·h`（`k = 0, 1, 2, …`），間距 `h > 0`。
  - 區間 `(a, b]` 的長度至少 `h`（`hab`），第 0 個格點 `c ≤ a`（在區間左邊），第 `n` 個格點 `c + nh > b`（在區間右邊）。
  - 結論：存在 `k₀` 和 `m`，使得
    - `k₀ + m + 1 ≤ n`（這一段在 `0..n` 之內）；
    - 第一個落在區間內的格點 `y₀ = c + k₀h` 滿足 `a < y₀ ≤ a + h`；
    - 最後一個 `y_m = c + (k₀+m)h ≤ b`，而下一個 `y_{m+1} > b`；
    - 最重要的：**`c + kh ∈ (a, b]` 若且唯若 `k₀ ≤ k ≤ k₀ + m`**。
  - 這正是第 138 章 `lattice_riemann` 要求的格點形狀（「第一個格點落在 `(a, a+h]`、最後一個落在 `(b−h, b]`」）。
- **證明思路**：
  1. 令 `k₀` = 最小的 `k` 使 `c + kh > a`（存在，因為 `k = n` 就滿足）。
  2. 令 `j₁` = 最小的 `j` 使 `c + jh > b`（存在，因為 `j = n` 就滿足）。
  3. `k₀ ≠ 0`（因為 `c ≤ a`），所以 `k₀ − 1` 的格點 `≤ a`，於是 `y₀ ≤ a + h`。
  4. 因為 `b − a ≥ h`，`j₁ > k₀`；令 `m = j₁ − k₀ − 1`。
  5. 由格點遞增，`(a, b]` 裡的格點恰好是 `k₀ ≤ k < j₁`。
- **Lean 證明逐段解說**：

**第一段：兩個「最小值」。**

```lean
  have hh0 := le_of_lt hh
  obtain ⟨k0, hk0, hk0min⟩ := FiniteGroup.exists_least (P := fun k => a < c + natCast k * h) n (by grind)
  obtain ⟨j1, hj1, hj1min⟩ := FiniteGroup.exists_least (P := fun k => b < c + natCast k * h) n hn
```

`hk0 : a < c + k₀h`，`hk0min : ∀ k < k₀, ¬(a < c + kh)`。`j₁` 同理。

**第二段：`k₀ ≥ 1`，並寫成 `k₁ + 1`。**

```lean
  have hk0pos : k0 ≠ 0 := by
    intro e; rw [e] at hk0
    have : c + natCast 0 * h = c := by rw [show natCast 0 = (0 : Real) from rfl, zero_mul, add_zero]
    grind
  obtain ⟨k1, rfl⟩ : ∃ k1, k0 = k1 + 1 := ⟨k0 - 1, by omega⟩
  have hprev : c + natCast k1 * h ≤ a := Classical.byContradiction fun h' => hk0min k1 (by omega) (lt_of_not_ge h')
```

`hprev` 就是「前一個格點 `≤ a`」，由最小性用反證法得到。

**第三段：`j₁ ≤ n`、`k₀ < j₁`，並定出 `m`。**

```lean
  have hj1n : j1 ≤ n := Classical.byContradiction fun h' => hj1min n (by omega) hn
  have hkj : k1 + 1 < j1 := Classical.byContradiction fun h' => by
    have := lin_mono (c := c) hh0 (show j1 ≤ k1 + 1 by omega); grind
  obtain ⟨m, hm⟩ : ∃ m, j1 = k1 + 1 + m + 1 := ⟨j1 - (k1 + 1) - 1, by omega⟩
```

`lin_mono` 是「`k ≤ l` ⇒ `c + kh ≤ c + lh`」（格點遞增）。若 `j₁ ≤ k₀`，則 `b < y_{j₁} ≤ y_{k₀} = y_{k₁} + h ≤ a + h ≤ b`，矛盾。

**第四段：一次驗證八個結論。**

```lean
  refine ⟨k1 + 1, m, by omega, ?_, ?_, ?_, ?_, fun k => ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩⟩
  · rw [hlat, Nat.add_zero]; exact hk0
  · rw [hlat, Nat.add_zero, hx0]; grind
  · rw [hlat]; exact Classical.byContradiction fun h' => hj1min (k1 + 1 + m) (by omega) (lt_of_not_ge h')
  · rw [hlat, show k1 + 1 + (m + 1) = j1 by omega]; exact hj1
  · exact Classical.byContradiction fun h' => hk0min k (by omega) h1
  · exact Classical.byContradiction fun h' => by
      have := lin_mono (c := c) hh0 (show j1 ≤ k by omega); grind
  · have := lin_mono (c := c) hh0 h1; grind
  · exact Classical.byContradiction fun h' => hj1min k (by omega) (lt_of_not_ge h')
```

`refine` 一次把整個 `∃ … ∧ … ∧ …` 的結構搭好，留下八個 `?_`，接著每個 `·` 處理一個：前四個是 `y₀` 與 `y_m`、`y_{m+1}` 的位置，後四個是「若且唯若」的兩個方向各兩半。幾乎每一個都是「用最小性 + 反證法」或「用格點遞增 `lin_mono`」。

### 定理：`Minilib.Log.indicator_sum`

- **Lean 敘述**：
  ```lean
  theorem indicator_sum {cond : Nat → Prop} {g : Nat → Real} {k0 m n : Nat}
      (hchar : ∀ k, cond k ↔ (k0 ≤ k ∧ k ≤ k0 + m)) (hle : k0 + m + 1 ≤ n) :
      partialSum (fun k => (if cond k then 1 else 0) * g k) (n + 1) = partialSum (fun i => g (k0 + i)) (m + 1) := by
  ```
- **白話翻譯**：
  - `cond`：一個關於 `k` 的條件，而且（`hchar`）`cond k` 成立恰好當 `k₀ ≤ k ≤ k₀ + m`。
  - `(if cond k then 1 else 0)` 是**指示函數**（indicator function）：條件成立時為 1，否則為 0。
  - 結論：`Σ_{k=0}^{n} 1[cond k]·g(k) = Σ_{i=0}^{m} g(k₀ + i)`。
  - 也就是「把整個 `0..n` 加總但只留滿足條件的項」等於「只加那連續的一段」。下一章用它把 `P(a < x ≤ b) = Σ 1[a < xₖ ≤ b] P(k)` 變成格點 Riemann 和。
- **證明思路**：把 `0..n` 切成三段 `[0, k₀)`、`[k₀, k₀+m]`、`(k₀+m, n]`。第一段與第三段的指示函數都是 0；中間段的指示函數都是 1。
- **Lean 證明逐段解說**：

```lean
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = k0 + ((m + 1) + r) := ⟨n + 1 - (k0 + (m + 1)), by omega⟩
  rw [hr, partialSum_split, partialSum_split]
```

先把 `n + 1` 寫成 `k₀ + (m + 1) + r`，再用兩次 `partialSum_split`（`Σ_{<n+m} = Σ_{<n} + Σ_{i<m} u(n+i)`）切成三段。

```lean
  have z1 : partialSum (fun k => (if cond k then 1 else 0) * g k) k0 = 0 := by
    rw [partialSum_congr' (v := fun _ => 0) fun k hk => by
      rw [ite_eq_right (fun h => by have := (hchar k).mp h; omega), zero_mul]]
    exact zero_sum k0
```

第一段：用 `partialSum_congr'`（兩個數列在前 `n` 項逐項相等，部分和就相等）把每一項換成 0。換的理由：`k < k₀` 時 `cond k` 不成立（否則 `hchar` 會給出 `k₀ ≤ k`，與 `k < k₀` 矛盾，`omega` 抓到），所以 `if` 取 `else` 分支（`ite_eq_right`）。最後 `zero_sum`：全 0 數列的部分和是 0。

```lean
  have mid : partialSum (fun i => (if cond (k0 + i) then 1 else 0) * g (k0 + i)) (m + 1)
      = partialSum (fun i => g (k0 + i)) (m + 1) :=
    partialSum_congr' fun i hi => by rw [ite_eq_left ((hchar _).mpr ⟨by omega, by omega⟩), one_mul]
```

中間段：條件成立，`if` 取 `then` 分支（`ite_eq_left`），`1 · g = g`。

第三段 `z2`、`z2'` 與第一段同理（`z2'` 只是把 `k0 + (m + 1 + i)` 和 `k0 + (m + 1) + i` 這兩種寫法對齊，用 `funext` 與 `omega`）。最後：

```lean
  rw [z1, mid, z2', zero_add, add_zero]
```

`0 + 中間 + 0 = 中間`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `Log.phi`（def） | 標準常態密度 `φ(x) = e^{−x²/2}/√(2π)` | 定義 |
| `Log.phi_pos` | `φ(x) > 0` | `exp_pos` 與 `√(2π) > 0` 的倒數為正 |
| `Log.phi_pos.sqrt_pos_of` | `X > 0` ⇒ `√X > 0` | `√X ≥ 0`；若 `√X = 0` 則 `X = √X·√X = 0`，矛盾（`where` 輔助引理） |
| `Log.log_sqrt` | `X > 0` ⇒ `log √X + log √X = log X` | `log_mul` 加上 `√X·√X = X`（`mul_self_sqrt`） |
| `Log.two_inv_half` | `y/2 + y/2 = y` | 提出 `y·(2·(1/2))`，用 `mul_inv_cancel` |
| `Log.llt_xsq` | `p + q = 1` 時 `d·(d/(Np) + d/(Nq)) = (d/√(Npq))²` | `generalize` 把 `√(Npq)` 換成 `σ`，證 `(1/σ)² = 1/(Npq)`、`1/(Np) = q/(Npq)`、`1/(Nq) = p/(Npq)`，再 `grind` |
| `Log.lin_mono` | `h ≥ 0`、`k ≤ l` ⇒ `c + kh ≤ c + lh` | `mul_le_mul_right` + `grind` |
| `Log.zero_sum` | 全 0 數列的部分和是 0 | 對 `n` 模式比對歸納 |

`llt_xsq` 的意義：上一章 `local_limit` 的結論裡出現 `d·(d/(np) + d/(nq))`，它其實就是 `x² = (d/σ)²`；這樣就能把局部極限定理改寫成 `η = 2 log P + log(2π) + log n + log p + log q + x²` 的形式，直接接上 `binom_eq_phi`。

## 本章值得注意的 Lean 寫法

- **`attribute [local instance] Classical.propDecidable`**：讓任何命題都能用在 `if … then … else` 中（見「定義與符號」）。
- **`theorem … where sqrt_pos_of …`** 與 **`phi_pos.sqrt_pos_of`**：`where` 附帶的輔助引理，全名是「主定理名.輔助名」，別的定理可以這樣引用。
- **`congrArg exp key`**：`congrArg f : a = b → f a = f b`，等式兩邊同時套用函式。
- **`generalize Real.sqrt (N * p * (1 - p)) = σ at s1 ss ⊢`**：只在指定的假設 `s1`、`ss` 與目標（`⊢`）中做替換。
- **`FiniteGroup.exists_least (P := fun k => ...) n (by grind)`**：以具名引數指定性質 `P` 為一個 lambda；良序原理的標準用法。
- **大型 `refine ⟨…, ?_, ?_, …, fun k => ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, …⟩⟩`**：一次搭好整個存在＋合取＋若且唯若的骨架；`fun ⟨h1, h2⟩ => …` 在 lambda 參數中直接拆開「且」。
- **`ite_eq_left` / `ite_eq_right`**：條件成立時 `if c then a else b = a`；不成立時 `= b`。
- **`(hchar k).mp h` / `.mpr`**：`↔` 的兩個方向，`mp` 是「左推右」，`mpr` 是「右推左」。
- **`show (fun i => ...) = fun i => ... from rfl`**：證明兩個 lambda「定義上相同」，用來把 `partialSum_split` 產生的形狀對齊。
- **`funext i`**：函數外延性——兩個函數在每一點相等就相等。

## 小結

本章為中央極限定理準備了三樣東西：精確恆等式 `P = h·φ(x)·e^{η/2}`（`binom_eq_phi`）、格點落在區間內恰為連續一段（`lattice_block`）、以及指示函數加總化為區塊加總（`indicator_sum`）。再加上 `llt_xsq` 把 `d²/(npq)` 寫成 `x²`，第 194 章（`CLT`）就能把「局部極限定理」與「格點 Riemann 和」（第 138 章）串起來，證明 de Moivre–Laplace 中央極限定理。
