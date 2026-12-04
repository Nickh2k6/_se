# 第 31 章　TwoSquares：Fermat 二平方和定理

> 原始檔：`Minilib/TwoSquares.lean`（約 196 行）　依賴：`NumberTheory`（第 7 章）、`Finite`（第 30 章）　新增公理：無

## 本章重點

這一章證明數論中著名的 **Fermat 二平方和定理**：若質數 `p` 除以 4 餘 1（例如 5、13、17、29），那麼 `p` 可以寫成兩個平方數的和（`5 = 1² + 2²`、`13 = 2² + 3²`、`29 = 2² + 5²`）。證明分兩大步：第一步 `sq_eq_neg_one` 用 Wilson 定理證明 `−1` 在模 `p` 下是某數 `x = (2m)!` 的平方；第二步是 **Thue 引理**的鴿籠論證——在 `(s+1)²` 個數對 `(u, v)` 中必有兩對「撞在一起」，相減得到一組小的 `(a, b)` 使 `p ∣ a² + b²`，再由大小限制推出 `a² + b² = p`。招牌定理是 `two_squares` 與 `sq_eq_neg_one`。

## 數學背景

### 同餘與「模 `p` 的平方」

`a ≡ b (mod p)`（讀作「`a` 與 `b` 模 `p` 同餘」）意思是 `p` 整除 `a − b`，也就是 `a`、`b` 除以 `p` 的餘數相同。「`−1` 是模 `p` 的平方」意思是存在整數 `x` 使 `x² ≡ −1 (mod p)`，即 `p ∣ x² + 1`。例：`p = 13`，`5² = 25 = 26 − 1 ≡ −1`。

### Wilson 定理（第 7 章）

對質數 `p`：`(p − 1)! ≡ −1 (mod p)`，也就是 `p ∣ (p − 1)! + 1`。例：`p = 5`，`4! = 24 = 25 − 1`。

### 第一步：`−1` 是平方（`p = 4m + 1`）

`p − 1 = 4m`，把 `(4m)!` 拆成前一半與後一半：

`(4m)! = [1 · 2 ⋯ 2m] · [(2m+1)(2m+2) ⋯ (4m)]`。

後半的每個因數 `2m + 1 + i` 加上 `2m − i` 剛好等於 `4m + 1 = p`，所以 `2m + 1 + i ≡ −(2m − i) (mod p)`。後半共 `2m` 個因數，於是

`後半 ≡ (−1)^{2m} · (2m)(2m−1)⋯1 = (2m)!`。

因此 `(4m)! ≡ ((2m)!)²`，配合 Wilson 定理 `(4m)! ≡ −1`，得到 `((2m)!)² ≡ −1`。取 `x = (2m)!` 即可。

### 第二步：Thue 引理（鴿籠原理）

令 `s = ⌊√p⌋`（不超過 `√p` 的最大整數），所以 `s² < p < (s+1)²`（`s² = p` 不可能，因為 `p` 是質數）。取 `y ≡ −x (mod p)`。

考慮所有 `(u, v)`，`0 ≤ u, v ≤ s`，共 `(s+1)² > p` 對。每對算出 `u + y·v` 除以 `p` 的餘數，只有 `p` 種可能，由鴿籠原理（第 30 章）必有兩對 `(u, v) ≠ (u', v')` 餘數相同。令 `A = u − u'`、`B = v − v'`，則

- `A + yB ≡ 0`，即 `A ≡ −yB ≡ xB`；
- `A² ≡ x²B² ≡ −B²`，所以 `p ∣ A² + B²`；
- `|A|, |B| ≤ s`，且不全為 0。

於是 `0 < A² + B² ≤ 2s² < 2p`，而 `A² + B²` 是 `p` 的倍數，只能等於 `p`。

## 定義與符號

本章只有一個新定義：

```lean
/-- `Π_{i<k} g i`（自然數）。 -/
def prodN (g : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodN g k * g k
```

`prodN g k` 是連乘積 `g(0) · g(1) ⋯ g(k−1)`（空乘積為 1）。用遞迴定義：乘到 `k + 1` 項就是「乘到 `k` 項再乘上 `g k`」。

沿用第 7 章（`NumberTheory`）的：

- `Prime p`：`2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p`（至少為 2，且因數只有 1 和自己）。所以 `hp.left : 2 ≤ p`、`hp.right` 是「因數只有 1 和 `p`」。
- `fact n`：階乘 `n!`，`fact (n+1) = (n+1) * fact n`。
- `wilson : Prime p → (fact (p - 1) + 1) % p = 0`。

本章大量在**自然數 `Nat`** 與**整數 `Int`** 之間切換：`(n : Int)` 或 `((n : Nat) : Int)` 表示把自然數「轉型」（cast）成整數。因為同餘牽涉負數與減法，在整數裡做比較方便；而最後答案要求自然數。

## 招牌定理精講

### 定理：`Minilib.NumberTheory.sq_eq_neg_one`

- **Lean 敘述**：

```lean
theorem sq_eq_neg_one {m : Nat} (hp : Prime (4 * m + 1)) :
    ((4 * m + 1 : Nat) : Int) ∣ (fact (2 * m) : Int) * fact (2 * m) + 1 := by
```

- **白話翻譯**：`m` 是自然數，`hp` 說 `4m + 1` 是質數。結論：**在整數中，`4m + 1` 整除 `((2m)!)² + 1`**，也就是 `((2m)!)² ≡ −1 (mod 4m+1)`。

- **證明思路**：照「數學背景」第一步：Wilson ⇒ `p ∣ (2m)! · 後半 + 1`；後半 `≡ (2m)!`；兩者相減。

- **Lean 證明逐段解說**：先看三個輔助引理（都用模式比對做歸納）：

```lean
/-- `(n + k)! = n! · Π_{i<k} (n + 1 + i)`。 -/
theorem fact_add (n : Nat) : ∀ k, fact (n + k) = fact n * prodN (fun i => n + 1 + i) k
```

把 `(n + k)!` 拆成 `n!` 乘上「後面 `k` 個因數」。

```lean
/-- `Π_{i<j} (n − i) · (n − j)! = n!`（`j ≤ n`）。 -/
theorem prodN_desc (n : Nat) : ∀ j, j ≤ n → prodN (fun i => n - i) j * fact (n - j) = fact n
```

「下降乘積」：`n(n−1)⋯(n−j+1) · (n−j)! = n!`。取 `j = n` 就得到 `Π_{i<n}(n − i) = n!`。

```lean
/-- `Π_{i<j} (2m + 1 + i) ≡ (−1)ʲ Π_{i<j} (2m − i)`（模 `4m + 1`）：每個因數 `2m + 1 + i ≡ −(2m − i)`。 -/
theorem prod_congr_neg (m : Nat) : ∀ j, j ≤ 2 * m →
    ((4 * m + 1 : Nat) : Int) ∣ (prodN (fun i => 2 * m + 1 + i) j : Int)
      - (-1) ^ j * (prodN (fun i => 2 * m - i) j : Int)
```

這是「後半 ≡ ±(2m)!」的核心。對 `j` 歸納：若 `P − (−1)ʲ Q = p·c`，則

`P·(2m+1+j) − (−1)^{j+1} Q·(2m−j) = p·c·(2m+1+j) + (−1)ʲ Q·p`，

所以 Lean 給出的倍數是 `c * (2 * m + 1 + j) + (-1) ^ j * (prodN … j)`，剩下的整數恆等式由 `push_cast`（把轉型往內推）與 `grind` 完成。前提 `j ≤ 2m` 是為了保證自然數減法 `2m − j` 不會被截成 0（`e1` 把它轉成真正的整數減法）。

主定理的證明：

```lean
  have hw := Nat.dvd_of_mod_eq_zero (wilson hp)
  rw [show 4 * m + 1 - 1 = 2 * m + 2 * m by omega, fact_add] at hw
```

Wilson 定理給出 `p ∣ (p−1)! + 1`；把 `p − 1` 改寫成 `2m + 2m`，再用 `fact_add` 拆開，`hw` 變成 `p ∣ (2m)! · Π_{i<2m}(2m+1+i) + 1`。

```lean
  obtain ⟨c, hc⟩ := prod_congr_neg m (2 * m) (Nat.le_refl _)
  have hQ := prodN_desc (2 * m) (2 * m) (Nat.le_refl _)
  rw [Nat.sub_self, show fact 0 = 1 from rfl, Nat.mul_one] at hQ
  rw [hQ, neg_one_pow_even, Int.one_mul] at hc
```

- 取 `j = 2m` 的 `prod_congr_neg`，拆出倍數 `c`：`後半 − (−1)^{2m}·Π(2m−i) = p·c`。
- `hQ`：`Π_{i<2m}(2m − i) · 0! = (2m)!`，化簡成 `Π(2m − i) = (2m)!`。
- 用 `hQ` 和 `neg_one_pow_even`（`(−1)^{2m} = 1`）改寫 `hc`：`後半 − (2m)! = p·c`。

```lean
  obtain ⟨d, hd⟩ := Int.natCast_dvd_natCast.mpr hw
  refine ⟨d - (fact (2 * m) : Int) * c, ?_⟩
  rw [Int.natCast_add, Int.natCast_mul] at hd
  grind
```

- 把 `hw` 從自然數的整除搬到整數（`Int.natCast_dvd_natCast`），拆出 `hd : (2m)!·後半 + 1 = p·d`。
- 宣告倍數是 `d − (2m)!·c`：因為 `((2m)!)² + 1 = (2m)!·後半 + 1 − (2m)!·(後半 − (2m)!) = p·d − (2m)!·p·c`。
- `grind` 根據 `hc`、`hd` 驗證這個環恆等式。

### 定理：`Minilib.NumberTheory.two_squares`

- **Lean 敘述**：

```lean
theorem two_squares {p : Nat} (hp : Prime p) (h4 : p % 4 = 1) : ∃ a b : Nat, a * a + b * b = p := by
```

- **白話翻譯**：`p` 是質數（`hp`），且 `p` 除以 4 餘 1（`h4`）。結論：**存在自然數 `a, b` 使 `a² + b² = p`。**

- **證明思路**：「數學背景」第二步（Thue 引理）。

- **Lean 證明逐段解說**：證明很長（約 80 行），分成六段看。

**(1) 準備：寫成 `4m + 1`，拿到 `x` 和 `s`。**

```lean
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  subst hm
  have hx := sq_eq_neg_one hp
  obtain ⟨x, hxd⟩ : ∃ x, x = fact (2 * m) := ⟨_, rfl⟩
  rw [← hxd] at hx
  have hp2 := hp.left
  obtain ⟨s, hs1, hs2⟩ := exists_sqrt_nat (4 * m + 1)
```

- `subst hm` 把所有的 `p` 都換成 `4 * m + 1`。
- `hx`：`p ∣ x² + 1`。這裡用 `obtain ⟨x, hxd⟩ : ∃ x, x = fact (2 * m)` 給 `(2m)!` 取一個新名字 `x`，之後 Lean 就把它當作普通變數，不會試圖展開階乘。
- `exists_sqrt_nat` 給出整數平方根 `s`：`s² ≤ p < (s+1)²`。

**(2) `s² < p`。**

```lean
  have hs3 : s * s < 4 * m + 1 := by
    refine Nat.lt_of_le_of_ne hs1 fun e => ?_
    rcases hp.right s ⟨s, e.symm⟩ with h | h
    · subst h; omega
    · rw [h] at e
      have : (4 * m + 1) * 2 ≤ (4 * m + 1) * (4 * m + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
```

已知 `s² ≤ p`，只要排除 `s² = p`（`e`）。若 `s² = p`，`s` 是 `p` 的因數，所以 `s = 1`（那 `p = 1`，與 `p ≥ 2` 矛盾）或 `s = p`（那 `p² = p`，但 `p² ≥ 2p > p`，矛盾）。

**(3) 取 `y ≡ −x`。**

```lean
  obtain ⟨y, hy⟩ : ∃ y, y = 4 * m + 1 - x % (4 * m + 1) := ⟨_, rfl⟩
  have hxy : ((4 * m + 1 : Nat) : Int) ∣ (x : Int) + y := by
    -- …（省略：把 x 寫成 p·(x/p) + x%p，則 x + y = p·(x/p + 1)）
```

`y = p − (x mod p)`，所以 `x + y` 是 `p` 的倍數，即 `y ≡ −x`。

**(4) 鴿籠：找到碰撞。**

```lean
  let N := (s + 1) * (s + 1)
  let f : Nat → Nat := fun i => (i / (s + 1) + y * (i % (s + 1))) % (4 * m + 1)
  have hcoll : ¬ ∀ i j, i < N → j < N → f i = f j → i = j := fun hinj =>
    absurd (pigeonhole_nat (4 * m + 1) N f (fun i _ => Nat.mod_lt _ (by omega)) hinj) (by omega)
  obtain ⟨i, j, hi, hj, hfij, hne⟩ : ∃ i j, i < N ∧ j < N ∧ f i = f j ∧ i ≠ j := by
    refine by_contra fun hno => hcoll fun i j hi hj hf => by_contra fun hne => hno ⟨i, j, hi, hj, hf, hne⟩
```

- 不直接列舉數對，而是把 `0 ≤ i < (s+1)²` 的每個 `i` 看成一對 `(u, v) = (i / (s+1), i % (s+1))`（商與餘數，兩者都在 `[0, s]`）。
- `f i` 就是 `(u + y·v) mod p`，值在 `[0, p)`。
- `hcoll`：如果 `f` 在 `[0, N)` 上單射，第 30 章的 `pigeonhole_nat` 給出 `N ≤ p`，但 `p < (s+1)² = N`，矛盾。
- 接著用兩次反證法把「不是單射」轉成「存在 `i ≠ j` 且 `f i = f j`」。

**(5) 換成 `u, v, u', v'`，算出 `A, B`。**

```lean
  -- …（省略：hu, hu', hv, hv' 給出 u, u', v, v' 都 ≤ s；hij 說 u = u' 且 v = v' ⇒ i = j）
  generalize i / (s + 1) = u at hu hij hf
  generalize j / (s + 1) = u' at hu' hij hf
  generalize i % (s + 1) = v at hv hij hf
  generalize j % (s + 1) = v' at hv' hij hf
  obtain ⟨A, hA⟩ : ∃ A : Int, A = (u : Nat) - (u' : Nat) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Int, B = (v : Nat) - (v' : Nat) := ⟨_, rfl⟩
  have h2 : ((4 * m + 1 : Nat) : Int) ∣ A * A + B * B := by
    obtain ⟨c1, hc1⟩ := dvd_sub_of_mod_eq hf
    obtain ⟨c2, hc2⟩ := hxy
    obtain ⟨c3, hc3⟩ := hx
    push_cast at hc1
    have e1 : A + (y : Int) * B = ((4 * m + 1 : Nat) : Int) * c1 := by rw [hA, hB]; grind
    exact ⟨_, two_sq_alg e1 hc2 hc3⟩
```

- `generalize i / (s + 1) = u at …`：把式子 `i / (s+1)` 換成新變數 `u`，忘掉它是怎麼來的，讓後面的算術更乾淨。
- `A = u − u'`、`B = v − v'`（在整數中相減，可以是負的）。
- `dvd_sub_of_mod_eq`：餘數相同 ⇒ 差是 `p` 的倍數，所以 `A + yB = p·c1`。
- 純代數引理 `two_sq_alg`：由 `A + YB = P c1`、`X + Y = P c2`、`X² + 1 = P c3` 推出 `A² + B² = P·(…)`。它的證明只有一行 `grind`。

**(6) 轉回自然數並套用大小限制。**

```lean
  have hab : ((A.natAbs * A.natAbs + B.natAbs * B.natAbs : Nat) : Int) = A * A + B * B := by
    push_cast; rw [Int.natAbs_mul_self' A, Int.natAbs_mul_self' B]
  refine ⟨A.natAbs, B.natAbs, eq_of_dvd_lt_two_mul ?_ ?_ ?_⟩
  · exact Int.natCast_dvd_natCast.mp (hab ▸ h2)
  · -- 不全為 0：否則 `i = j`
    -- …（省略：若 a² + b² = 0，則 |A| = |B| = 0，於是 u = u'、v = v'，由 hij 得 i = j，與 hne 矛盾）
  · have ha : A.natAbs ≤ s := by omega
    have hb : B.natAbs ≤ s := by omega
    have := Nat.mul_le_mul ha ha
    have := Nat.mul_le_mul hb hb
    omega
```

- 答案是 `a = |A|`、`b = |B|`（`Int.natAbs` 是整數的絕對值，結果是自然數）。`hab` 說 `|A|² + |B|²` 轉成整數後等於 `A² + B²`。
- `eq_of_dvd_lt_two_mul`：若 `p ∣ n` 且 `0 < n < 2p`，則 `n = p`。要證三個前提：
  1. `p ∣ a² + b²`：由 `h2` 搬回自然數。
  2. `0 < a² + b²`：反證，若為 0 則 `(u, v) = (u', v')`，與 `i ≠ j` 矛盾。
  3. `a² + b² < 2p`：`|A|, |B| ≤ s`，所以 `a² + b² ≤ 2s² < 2p`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `fact_add` | `(n + k)! = n! · Π_{i<k}(n + 1 + i)` | 對 `k` 歸納，`rw` 乘法交換、結合律。 |
| `prodN_desc` | `j ≤ n` 時 `Π_{i<j}(n − i) · (n − j)! = n!` | 對 `j` 歸納，把 `(n−j)!` 拆成 `(n−j)·(n−j−1)!`。 |
| `prod_congr_neg` | `Π_{i<j}(2m+1+i) ≡ (−1)ʲ Π_{i<j}(2m−i) (mod 4m+1)` | 對 `j` 歸納，給出明確倍數，`push_cast` + `grind`。 |
| `neg_one_pow_even` | `(−1)^{2m} = 1` | 對 `m` 歸納，`Int.pow_succ` 展開兩次。 |
| `exists_sqrt_nat` | 每個 `n` 都有整數平方根 `s`：`s² ≤ n < (s+1)²` | 對 `n` 歸納，看 `n + 1` 是否已達 `(s+1)²`，分情況。 |
| `dvd_sub_of_mod_eq` | `a % p = b % p` ⇒ `p ∣ a − b`（整數） | 用 `a = p·(a/p) + a%p` 改寫後 `grind`。 |
| `eq_of_dvd_lt_two_mul` | `p ∣ n`、`0 < n < 2p` ⇒ `n = p` | 寫 `n = p·k`，對 `k = 0, 1, ≥2` 分情況。 |
| `two_sq_alg` | `A + YB = Pc₁`、`X + Y = Pc₂`、`X² + 1 = Pc₃` ⇒ `A² + B² = P·((c₁ − c₂B)(A + XB) + c₃B²)` | 一行 `grind`（環恆等式）。 |

## 本章值得注意的 Lean 寫法

- **自然數與整數的轉型**：`((4 * m + 1 : Nat) : Int)` 先在自然數中算出 `4m+1` 再轉成整數。`push_cast` 把轉型往內推（例如 `↑(a * b)` 變成 `↑a * ↑b`）；`exact_mod_cast` 讓 Lean 在比對時自動處理轉型；`Int.natCast_dvd_natCast` 在「自然數整除」與「轉型後的整數整除」之間互換。
- **`obtain ⟨x, hxd⟩ : ∃ x, x = fact (2 * m) := ⟨_, rfl⟩`**：「給一個式子取名字」的小技巧，之後用 `rw [← hxd]` 把式子換成名字。
- **`subst hm`**：有 `hm : p = 4 * m + 1` 時，把變數 `p` 全部替換掉並刪除。
- **`generalize e = u at h₁ h₂`**：把假設中的式子 `e` 換成全新的變數 `u`，切斷它和原式的關係。
- **`clear hfij`**：刪除不再需要的假設，讓後續 `generalize` 不會受它影響。
- **`Int.natAbs`**：整數的絕對值，回傳自然數。`Int.natAbs_mul_self'` 說 `(|a| : Int) * |a| = a * a`。
- **`rcases k with _ | _ | k`**：把自然數 `k` 分成 `0`、`1`、`k + 2` 三種情況。
- **`grind`**：本書約定的自動化策略指令（見第 5 章 `Grind`），用來驗證整數上的環恆等式，例如 `two_sq_alg` 整個證明就是 `grind`。
- **用 `i / (s+1)`、`i % (s+1)` 編碼數對**：避免引入「數對的有限集合」，直接沿用自然數版的鴿籠原理 `pigeonhole_nat`。

## 小結

本章用 Wilson 定理證明 `p = 4m + 1` 時 `((2m)!)² ≡ −1 (mod p)`，再用 Thue 引理的鴿籠論證找出小的 `(a, b)` 使 `p ∣ a² + b²`，最後由 `0 < a² + b² < 2p` 得 `a² + b² = p`。第 32 章（`QuadResidue`）會 `import Minilib.TwoSquares`，沿用 `sq_eq_neg_one` 討論 `−1` 何時是模 `p` 的平方。
