# 第 191 章　BinomLog：二項機率的對數分解

> 原始檔：`Minilib/BinomLog.lean`（約 94 行）　依賴：`Stirling`（第 189 章）、`BernoulliProc`（第 124 章）、`ExpPowBound`（第 71 章）　新增公理：無（本層零公理）

## 本章重點

這章是局部極限定理（第 192 章）的「會計帳」：它把二項機率 `C(n,k) pᵏ (1−p)ⁿ⁻ᵏ` 取對數，拆成「Stirling 修正項 `Dm` 的部分」加上「`(2m+1) log m` 這類明確的部分」。三個重點：

1. **`choose_mul_fact`**：`C(n, k) · k! · (n − k)! = n!`——課本上「組合數公式」的乘法版，在本庫要從 Pascal 遞迴定義重新證明。
2. **`log_npow`**：`log(xᵏ) = k · log x`。
3. **`two_log_binom`**：二項機率的「兩倍對數」恆等式。

這章沒有任何極限或不等式，全是**代數恆等式**；但它讓第 192 章可以直接把 Stirling 公式（第 189 章：`Dm m → log(2π)`）代進二項機率裡。

## 數學背景

### 二項機率

丟一枚「出現正面的機率為 `p`」的硬幣 `n` 次，恰好出現 `k` 次正面的機率是

```
P(k) = C(n, k) · pᵏ · (1 − p)ⁿ⁻ᵏ
```

其中 `C(n, k)`（二項係數，binomial coefficient，「從 n 個裡選 k 個」的方法數）`= n! / (k! (n−k)!)`。

### Stirling 公式與 `Dm`

Stirling 公式（Stirling's formula）說 `m! ≈ √(2πm) · (m/e)ᵐ`。取對數再乘以 2：

```
2 log m! ≈ log(2π) + (2m + 1) log m − 2m
```

第 189 章把「誤差」定義成一個數列：

```
Dm m = 2 log(m!) − (2m + 1) log m + 2m
```

並證明 `Dm m → log(2π)`（當 `m → ∞`）。所以只要把 `2 log m!` 換成 `Dm m + (2m+1) log m − 2m`，就能把階乘「翻譯」成 Stirling 的語言。

### 本章的主恆等式

由 `C(n,k) = n!/(k!(n−k)!)`：

```
2 log P(k) = 2 log n! − 2 log k! − 2 log (n−k)! + 2k log p + 2(n−k) log(1−p)
```

再把三個 `2 log m!` 都換成 `Dm m + (2m+1) log m − 2m`。其中 `−2n + 2k + 2(n−k) = 0` 正好抵消，於是

```
2 log P(k) = Dₙ − D_k − D_{n−k}
           + (2n+1) log n − (2k+1) log k − (2(n−k)+1) log(n−k)
           + 2k log p + 2(n−k) log(1−p)
```

這就是 `two_log_binom`。第 192 章會讓 `n → ∞`、`k ≈ np`，此時 `Dₙ − D_k − D_{n−k} → log(2π) − 2 log(2π) = −log(2π)`，剩下的 `log` 項則交給第 190 章的 Taylor 估計處理。

## 定義與符號

本章沒有新的 `def`（只有一個 `where` 輔助引理，見下），沿用：

- `Binomial.choose`（第 6 章）：用 Pascal 遞迴定義的二項係數
  ```lean
  def choose : Nat → Nat → Nat
    | _, 0 => 1
    | 0, _ + 1 => 0
    | n + 1, k + 1 => choose n k + choose n (k + 1)
  ```
- `NumberTheory.fact`（第 7 章）：`fact 0 = 1`、`fact (n+1) = (n+1) * fact n`。
- `npow x k`（第 3 章 `Algebra`）：`x` 的 `k` 次方，遞迴定義為 `npow a 0 = 1`、`npow a (n+1) = npow a n * a`。
- `natCast k`：把自然數 `k` 轉成實數（第 12 章 `Real`）。
- `Dm`（第 189 章 `Stirling`）：
  ```lean
  noncomputable def Dm (m : Nat) : Real :=
    (1 + 1) * log (natCast (NumberTheory.fact m)) - (natCast m + natCast m + 1) * log (natCast m)
      + (natCast m + natCast m)
  ```

## 招牌定理精講

### 定理：`Minilib.Log.choose_mul_fact`

- **Lean 敘述**：
  ```lean
  theorem choose_mul_fact : ∀ n k, k ≤ n →
      Binomial.choose n k * NumberTheory.fact k * NumberTheory.fact (n - k) = NumberTheory.fact n
  ```
- **白話翻譯**：對所有自然數 `n, k`，若 `k ≤ n`，則 `C(n,k) · k! · (n−k)! = n!`。
- **證明思路**：對 `n, k` 同時遞迴（數學歸納法）。
  - `k = 0`：`C(n,0) · 0! · n! = 1 · 1 · n!`。
  - `n = 0, k ≥ 1`：與 `k ≤ n` 矛盾。
  - `n+1, k+1`：用 Pascal 公式 `C(n+1,k+1) = C(n,k) + C(n,k+1)`，要證
    `(C(n,k) + C(n,k+1)) · (k+1)! · (n−k)! = (n+1)!`。
    - 若 `k < n`：歸納假設給出 `C(n,k) k! (n−k)! = n!` 與 `C(n,k+1) (k+1)! (n−k−1)! = n!`。寫 `(n−k)! = (n−k)·(n−k−1)!`、`(k+1)! = (k+1)·k!`，左邊 `= (k+1)·n! + (n−k)·n! = (n+1)·n!`。
    - 若 `k = n`：`C(n, n+1) = 0`、`C(n,n) = 1`，直接算。
- **Lean 證明逐段解說**：

**模式比對（pattern matching）寫法的歸納。**

```lean
  | n, 0, _ => by rw [Binomial.choose_zero_right, Nat.sub_zero]; show 1 * 1 * _ = _; omega
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, k + 1, h => by
```

這個定理沒有用 `induction` tactic，而是像寫遞迴函式一樣，對 `(n, k)` 分三種形狀各給一個證明；在第三種情形裡呼叫 `choose_mul_fact n k ...` 就是使用歸納假設（Lean 會自動檢查參數變小、遞迴會終止）。

- 第一種：`k = 0`，改寫 `C(n,0) = 1`、`n − 0 = n`，然後 `show 1 * 1 * _ = _` 把目標「看成」`1 * 1 * n! = n!`（`0! = 1` 是定義上成立的），`omega` 收尾。
- 第二種：`absurd h (by omega)`——`h : k+1 ≤ 0` 不可能成立，用 `omega` 證明它的否定，`absurd` 得出任何目標。

**第三種情形，先展開。**

```lean
    rw [Binomial.choose_succ_succ, show n + 1 - (k + 1) = n - k by omega]
    have h1 := choose_mul_fact n k (by omega)
    show (Binomial.choose n k + Binomial.choose n (k + 1)) * ((k + 1) * NumberTheory.fact k) * NumberTheory.fact (n - k)
      = (n + 1) * NumberTheory.fact n
    rcases Nat.lt_or_ge k n with hk | hk
```

用 Pascal 公式改寫，`h1` 是第一個歸納假設，`show` 把 `(k+1)!` 與 `(n+1)!` 依定義展開一層。再用 `rcases` 分成 `k < n` 與 `k ≥ n` 兩種情形。

**`k < n` 的情形：把階乘「藏起來」交給 `grind`。**

```lean
    · have h2 := choose_mul_fact n (k + 1) (by omega)
      have e : NumberTheory.fact (n - k) = (n - k) * NumberTheory.fact (n - (k + 1)) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega]; rfl
      rw [e] at h1 ⊢
      have e2 : NumberTheory.fact (k + 1) = (k + 1) * NumberTheory.fact k := rfl
      rw [e2] at h2
      generalize NumberTheory.fact k = a at *
      generalize NumberTheory.fact (n - (k + 1)) = b at *
      generalize NumberTheory.fact n = c at *
      generalize Binomial.choose n k = x at *
      generalize Binomial.choose n (k + 1) = y at *
      obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + d - k = d + 1 by omega] at *
      grind
```

- `h2` 是第二個歸納假設；`e`、`e2` 把階乘各展開一層。
- 五個 `generalize ... = a at *`：把 `k!`、`(n−k−1)!`、`n!`、`C(n,k)`、`C(n,k+1)` 換成普通的變數 `a, b, c, x, y`。這樣目標就變成「純多項式」問題：已知 `x·a·((n−k)·b) = c`、`y·((k+1)·a)·b = c`，證 `(x + y)·((k+1)·a)·((n−k)·b) = (n+1)·c`。
- 自然數減法很麻煩（`3 − 5 = 0`），所以作者用 `obtain ⟨d, rfl⟩` 把 `n` 寫成 `k + 1 + d`，再把 `n − k` 改寫成 `d + 1`，徹底消除減法。之後 `grind` 就能完成多項式推理。

**`k = n` 的情形。**

```lean
    · obtain rfl : k = n := by omega
      rw [Binomial.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.sub_self, Binomial.choose_self]
      show (1 + 0) * ((k + 1) * NumberTheory.fact k) * 1 = (k + 1) * NumberTheory.fact k
      simp
```

`C(n, n+1) = 0`（`choose_eq_zero_of_lt`）、`n − n = 0`、`C(n,n) = 1`，於是目標化成 `(1 + 0)·((k+1)·k!)·1 = (k+1)·k!`，`simp` 化簡即可。

### 定理：`Minilib.Log.two_log_binom`

- **Lean 敘述**：
  ```lean
  theorem two_log_binom {n k : Nat} (hk : k ≤ n) {p : Real} (hp : 0 < p) (hq : 0 < 1 - p) :
      (1 + 1) * log (natCast (Binomial.choose n k) * npow p k * npow (1 - p) (n - k))
        = Dm n - Dm k - Dm (n - k) + (natCast n + natCast n + 1) * log (natCast n)
          - (natCast k + natCast k + 1) * log (natCast k)
          - (natCast (n - k) + natCast (n - k) + 1) * log (natCast (n - k))
          + (1 + 1) * (natCast k * log p) + (1 + 1) * (natCast (n - k) * log (1 - p)) := by
  ```
- **白話翻譯**：
  - `k ≤ n` 是自然數；`p` 是實數，`0 < p` 且 `0 < 1 − p`，也就是 `0 < p < 1`（硬幣兩面都有機會出現）。
  - 左邊是 `2 log(C(n,k) pᵏ (1−p)ⁿ⁻ᵏ)`，即二項機率的兩倍對數。
  - 右邊就是「數學背景」最後那條式子。
  - 一句話：**二項機率的兩倍對數，等於三個 Stirling 修正項的組合，加上明確的 `log` 項。**
- **證明思路**：`log` 把乘法變加法（`log(xy) = log x + log y`），把次方變乘法（`log xᵏ = k log x`）；`log C(n,k) = log n! − log k! − log (n−k)!`；然後用 `Dm` 的定義代換，最後用 `n = k + (n−k)` 讓 `2m` 項抵消。
- **Lean 證明逐段解說**：

**第一段：各種「正數」事實。**`log` 的乘法公式 `log_mul` 要求兩個因子都是正數，所以先收集：

```lean
  have hc := choose_mul_fact n k hk
  have fk := fact_pos_real k; have fnk := fact_pos_real (n - k); have fn := fact_pos_real n
  have hC : (0 : Real) < natCast (Binomial.choose n k) := by
    refine natCast_pos _ (Nat.pos_of_ne_zero fun e => ?_)
    rw [e] at hc; have := NumberTheory.fact_pos n; simp at hc; omega
```

`hC` 證 `C(n,k) > 0`：若 `C(n,k) = 0`，代入 `hc` 會得到 `0 = n!`，但 `n! > 0`，矛盾。

**第二段：`log C(n,k)` 的分解。**

```lean
  have hcR : natCast (Binomial.choose n k) * natCast (NumberTheory.fact k) * natCast (NumberTheory.fact (n - k))
      = natCast (NumberTheory.fact n) := by rw [← natCast_mul, ← natCast_mul, hc]
  have hlogC : log (natCast (Binomial.choose n k)) = log (natCast (NumberTheory.fact n))
      - log (natCast (NumberTheory.fact k)) - log (natCast (NumberTheory.fact (n - k))) := by
    rw [← hcR, log_mul (mul_pos hC fk) fnk, log_mul hC fk]; grind
```

`hcR` 是把 `choose_mul_fact` 從自然數「搬」到實數（`natCast_mul`：`natCast (a*b) = natCast a * natCast b`）。`hlogC` 對它取 `log`，用兩次 `log_mul` 拆開，再移項。

**第三段：展開左邊並收尾。**

```lean
  have hpk := npow_pos' hp k; have hqk := npow_pos' hq (n - k)
  rw [log_mul (mul_pos hC hpk) hqk, log_mul hC hpk, hlogC, log_npow hp, log_npow hq]
  have a := two_log_fact n; have b := two_log_fact k; have c := two_log_fact (n - k)
  have e : natCast n = natCast k + natCast (n - k) := by rw [← natCast_add]; congr 1; omega
  grind
```

- `rw` 把左邊的 `log(C · pᵏ · qⁿ⁻ᵏ)` 拆成 `log C + k log p + (n−k) log q`，並代入 `hlogC`。
- `a, b, c` 是 `2 log m! = Dm m + (2m+1) log m − 2m`（分別對 `m = n, k, n−k`）。
- `e`：`n = k + (n − k)`（在實數裡）——這是讓 `−2n + 2k + 2(n−k) = 0` 抵消的關鍵。
- 之後所有東西都是線性的，`grind` 一次搞定。

**`where` 輔助引理。**

```lean
where
  npow_pos' {t : Real} (ht : 0 < t) : ∀ n : Nat, 0 < npow t n
    | 0 => zero_lt_one
    | n + 1 => mul_pos (npow_pos' ht n) ht
```

正數的任意次方仍是正數，同樣用模式比對做歸納。`where` 讓這個小引理只附屬於 `two_log_binom`（全名是 `Log.two_log_binom.npow_pos'`）。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `Log.log_npow` | `x > 0` 時 `log(xᵏ) = k · log x` | 由 `npow_exp`：`(e^y)ᵏ = e^{k y}`，取 `y = log x` 再用 `log_exp` |
| `Log.two_log_fact` | `2 log m! = Dm m + (2m + 1) log m − 2m` | `unfold Dm` 後 `grind`（就是 `Dm` 定義的移項） |
| `Log.two_log_binom.npow_pos'` | 正數的自然數次方為正 | 對次方歸納，`mul_pos` |

## 本章值得注意的 Lean 寫法

- **用模式比對寫歸納證明**：`theorem foo : ∀ n k, ... | n, 0, _ => ... | 0, _ + 1, h => ... | n + 1, k + 1, h => ...`。在證明中直接呼叫 `foo n k ...` 就是用歸納假設；Lean 會自動檢查遞迴參數有變小（結構遞迴）。
- **`absurd h (by omega)`**：`absurd : a → ¬a → b`，手上有矛盾的假設就能推出任何目標。
- **`show ...`**：把目標換成一個「定義上相等」的形式（例如把 `fact (k+1)` 寫成 `(k+1) * fact k`），讓後續 tactic 看得懂。
- **`generalize e = x at *`**：把所有出現的式子 `e` 換成一個新的變數 `x`。目的是讓 `grind` 把階乘當成「不透明的數」，只做多項式推理。
- **`obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨..., by omega⟩`**：先證明存在 `d` 使 `n = k + 1 + d`，然後用 `rfl` 模式直接把 `n` 全部代換掉。這是處理自然數減法的常見技巧。
- **`obtain rfl : k = n := by omega`**：同理，直接把 `n` 換成 `k`（或反之）。
- **`congr 1`**：目標是 `natCast A = natCast B` 時，化簡成 `A = B`。
- **`where`**：在定理後面附帶定義一個區域輔助引理。

## 小結

本章完成了把二項機率「翻譯」成 Stirling 語言的代數工作：`choose_mul_fact` 從 Pascal 遞迴證出 `C(n,k) k! (n−k)! = n!`，`two_log_binom` 則寫出二項機率兩倍對數的精確分解。它被第 192 章（`LocalLimit`）直接匯入，在那裡配合第 189 章的 `Dm → log(2π)` 與第 190 章的 `log` Taylor 估計，證明二項機率趨近常態密度。
