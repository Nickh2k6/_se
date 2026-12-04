# 第 6 章　Binomial：二項式係數與二項式定理

> 原始檔：`Minilib/Binomial.lean`（約 305 行）　依賴：`Grind`（第 5 章；因而間接依賴 `Order` 第 4 章、`Algebra` 第 3 章）　新增公理：無

## 本章重點

這一章在**任意交換環**（commutative ring，有加、減、乘，而且乘法可交換的代數結構，例如整數、實數）上證明了**二項式定理**：

```
(a + b)ⁿ = Σ_{k=0}^{n} C(n, k)·aᵏ·bⁿ⁻ᵏ
```

為了做到這件事，本章自己定義了三樣工具：用 Pascal 三角形遞迴定義的二項式係數 `choose`、把自然數「乘」到環元素上的 `nsmul`、以及有限和 `sumRange`。招牌定理是二項式定理 `binomial`、**吸收恆等式** `succ_mul_choose`（`(k+1)·C(n+1, k+1) = (n+1)·C(n, k)`），以及由它推出的 `sum_nsmul_term`——這正是機率論裡「二項分布的期望值是 `n·p`」的代數核心。本章是零公理的，後面的組合恆等式（第 22 章 `ChooseIdent`）、冪級數（第 40 章 `PowerSeries`）、離散機率（第 162 章 `DiscreteProb`）等都建立在它上面。

## 數學背景

### 二項式係數與 Pascal 三角形

`C(n, k)`（讀作「n 取 k」）是「從 n 個東西裡挑 k 個的方法數」。高中常見的公式是 `C(n, k) = n! / (k!(n−k)!)`，但這個公式有除法，在電腦上證明東西很不方便。本章改用 **Pascal 遞迴**：

```
C(n, 0) = 1
C(0, k+1) = 0
C(n+1, k+1) = C(n, k) + C(n, k+1)
```

直覺：要從 `n+1` 個東西裡挑 `k+1` 個，看「最後一個東西有沒有被挑」：有被挑，剩下要從前 `n` 個挑 `k` 個；沒被挑，就要從前 `n` 個挑 `k+1` 個。這就是 Pascal 三角形「每個數等於左上加右上」的規則。

這個定義的好處是：`k > n` 時自動得到 `C(n, k) = 0`（從 3 個東西裡挑 5 個，方法數是 0），不需要特別處理。

### 二項式定理的紙筆證明

對 `n` 做數學歸納法。假設 `(a+b)ⁿ = Σ_k C(n,k) aᵏ bⁿ⁻ᵏ`，那麼

```
(a+b)ⁿ⁺¹ = a·(a+b)ⁿ + b·(a+b)ⁿ
         = Σ_k C(n,k) aᵏ⁺¹ bⁿ⁻ᵏ  +  Σ_k C(n,k) aᵏ bⁿ⁺¹⁻ᵏ
```

把第二個和的指標平移一格，讓兩個和裡 `a` 的次方對齊，同次方的係數加起來就是 `C(n,k) + C(n,k+1) = C(n+1,k+1)`（Pascal 規則），剛好得到 `(a+b)ⁿ⁺¹` 的展開式。難的地方只在於「指標平移」與「頭尾多出來的項」要小心處理，Lean 證明大部分篇幅都花在這裡。

### 吸收恆等式與二項分布

**吸收恆等式**（absorption identity）說 `k·C(n, k) = n·C(n−1, k−1)`；本章寫成不用減法的版本 `(k+1)·C(n+1, k+1) = (n+1)·C(n, k)`。用階乘公式一眼就看得出來，但本章沒有階乘公式，只能從 Pascal 遞迴硬證。

它的用途：如果把二項式定理裡的 `a` 換成機率 `p`、`b` 換成 `1−p`，那麼 `C(n,k) pᵏ (1−p)ⁿ⁻ᵏ` 就是「丟 `n` 次硬幣恰好 `k` 次正面」的機率（**二項分布**）。期望值 `Σ k·C(n,k) pᵏ(1−p)ⁿ⁻ᵏ` 用吸收恆等式把 `k` 吸進係數裡，再用一次二項式定理，就得到 `n·p`。本章的 `sum_nsmul_term` 正是這個計算在一般交換環上的版本。

## 定義與符號

本章開頭有 `variable {R : Type} [CommRing R]`，意思是：之後所有提到 `R` 的定理都自動加上「`R` 是某個型別，而且是交換環」這個參數（`[...]` 是型別類別參數，見第 1 章）。`open Ring CommRing` 讓我們可以直接寫 `mul_comm`、`left_distrib` 等環公理的短名稱（這些公理在第 3 章 `Algebra` 定義）。

### `choose`：二項式係數

```lean
/-- 二項式係數（Pascal 三角形）。 -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)
```

- 型別 `Nat → Nat → Nat`：吃兩個自然數 `n`、`k`，吐出一個自然數。
- 三行 `|` 是**模式比對**（pattern matching）：依照輸入的「長相」分情況。`_` 表示「什麼都可以」，`k + 1` 表示「某個數的後繼，也就是 ≥ 1 的數」。
- 三種情況正好對應上面 Pascal 遞迴的三條規則。因為遞迴呼叫的第一個參數從 `n + 1` 變成 `n`，Lean 能自動確認它會停止。

### `nsmul`：自然數倍

```lean
/-- `nsmul m x = x + ⋯ + x`（`m` 個）。 -/
def nsmul (m : Nat) (x : R) : R :=
  match m with
  | 0 => 0
  | m + 1 => nsmul m x + x
```

在一般環裡，`C(n, k)` 是自然數，而 `aᵏ bⁿ⁻ᵏ` 是環元素，兩者不能直接相乘。本章的作法是：「自然數 `m` 乘上 `x`」就定義成 `x` 自己加 `m` 次。這樣就**不需要**先定義「自然數怎麼嵌入任意環」。`match m with` 是在函式本體裡做模式比對，作用和上面 `choose` 的寫法一樣。

### `sumRange`：有限和

```lean
/-- `sumRange f n = f 0 + f 1 + ⋯ + f (n − 1)`。 -/
def sumRange (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumRange f n + f n
```

- `f : Nat → R` 是「第 k 項是多少」的函式。
- `sumRange f n` 是前 `n` 項（指標 `0` 到 `n − 1`）的和，相當於 `Σ_{k<n} f k`。注意是**不含 `n`** 的。所以「`k` 從 0 到 `n`」要寫成 `sumRange f (n + 1)`。

### `term`：二項展開的第 k 項

```lean
/-- 第 `k` 項 `C(n, k)·aᵏ·bⁿ⁻ᵏ`。 -/
def term (a b : R) (n k : Nat) : R := nsmul (choose n k) (npow a k * npow b (n - k))
```

`npow a k` 是 `a` 的 `k` 次方，定義在第 3 章 `Algebra`：`npow a 0 = 1`、`npow a (n+1) = npow a n * a`。注意 `n - k` 是自然數減法，`k > n` 時會變成 0（不會變負數），但那時 `choose n k = 0`，整項是 0，所以不影響。

## 招牌定理精講

### 定理：`Minilib.Binomial.binomial`

- **Lean 敘述**：

```lean
theorem binomial (a b : R) (n : Nat) : npow (a + b) n = sumRange (term a b n) (n + 1) := by
```

- **白話翻譯**：`a`、`b` 是交換環 `R` 裡任意兩個元素，`n` 是任意自然數。`npow (a + b) n` 是 `(a+b)ⁿ`；`sumRange (term a b n) (n + 1)` 是 `Σ_{k=0}^{n} C(n,k)·aᵏ·bⁿ⁻ᵏ`。定理說：**`(a + b)ⁿ` 等於二項展開式**。

- **證明思路**：對 `n` 歸納。
  1. `n = 0`：兩邊都是 `1`。
  2. 歸納步驟：`(a+b)ⁿ⁺¹ = a·(a+b)ⁿ + b·(a+b)ⁿ`，再用歸納假設把 `(a+b)ⁿ` 換成展開式。
  3. 把 `a·Σ T(n,k)` 改寫成 `Σ X(k)`，其中 `X(k) = C(n,k)·aᵏ⁺¹·bⁿ⁻ᵏ`。
  4. 把 `b·Σ T(n,k)` 的首項（`k = 0`，等於 `bⁿ⁺¹`）拆出來，剩下的平移成 `Σ Y(k)`，其中 `Y(k) = C(n,k+1)·aᵏ⁺¹·bⁿ⁻ᵏ`。
  5. 右邊 `Σ T(n+1,k)` 也拆出首項 `bⁿ⁺¹`，剩下的每一項用 Pascal 規則拆成 `X(k) + Y(k)`。
  6. `Y` 的最後一項含 `C(n, n+1) = 0`，可以丟掉。兩邊就一樣了。

- **Lean 證明逐段解說**：

**基底情形**：

```lean
  induction n with
  | zero =>
    show (One.one : R) = 0 + nsmul 1 (One.one * One.one)
    rw [nsmul_one, zero_add]; exact (Ring.mul_one _).symm
```

`induction n with` 對 `n` 做歸納（見第 1 章）。`n = 0` 時，左邊 `npow (a+b) 0` 依定義是 `One.one`；右邊 `sumRange (term a b 0) 1` 依定義展開成 `0 + term a b 0 0 = 0 + nsmul 1 (1 * 1)`（`choose 0 0 = 1`，`a⁰ = b⁰ = 1`）。`show` 這個 tactic 的作用是「把目標換成一個**定義上相等**的寫法」，讓後面的 `rw` 看得到要改寫的東西。接著 `nsmul 1 x = x`、`0 + x = x`，最後剩 `1 = 1 * 1`，用 `mul_one` 的反方向（`.symm`）收尾。

**歸納步驟：先準備小零件**：

```lean
  | succ n ih =>
    -- 左邊：`(a + b)ⁿ⁺¹ = a·(a+b)ⁿ + b·(a+b)ⁿ`
    have hL : npow (a + b) (n + 1) = a * npow (a + b) n + b * npow (a + b) n := by
      rw [npow_succ, mul_comm, right_distrib]
    -- `a·T(n,k)` 與 `b·T(n,k+1)` 都寫成 `C·aᵏ⁺¹bⁿ⁻ᵏ` 的形狀
    let X : Nat → R := fun k => nsmul (choose n k) (npow a (k + 1) * npow b (n - k))
    let Y : Nat → R := fun k => nsmul (choose n (k + 1)) (npow a (k + 1) * npow b (n - k))
```

`hL` 對應紙筆證明第 2 步：`(a+b)ⁿ⁺¹ = (a+b)ⁿ·(a+b)`，交換再分配。`let X := …` 在證明裡**取一個區域性的名字**，就像 Python 裡在函式中先寫 `X = lambda k: ...`，讓之後的式子短一點。

```lean
    have hX : ∀ k, a * term a b n k = X k := fun k => by
      show a * nsmul _ _ = nsmul _ _
      rw [mul_nsmul, ← mul_assoc, mul_npow]
    have hY : ∀ k, k < n + 1 → b * term a b n (k + 1) = Y k := fun k hk => by
      show b * nsmul _ _ = nsmul _ _
      cases Nat.lt_or_ge k n with
      | inl hlt =>
        rw [mul_nsmul]
        have e : n - k = n - (k + 1) + 1 := by omega
        rw [e, ← mul_npow b (n - (k + 1)), ← mul_assoc, mul_comm b (npow a (k + 1)), mul_assoc]
      | inr hge =>
        have hk' : k = n := by omega
        rw [hk', choose_eq_zero_of_lt (Nat.lt_succ_self n), nsmul_zero, nsmul_zero, mul_zero]
```

- `hX`：`a · C(n,k)aᵏbⁿ⁻ᵏ = C(n,k)aᵏ⁺¹bⁿ⁻ᵏ`。用 `mul_nsmul`（`c * nsmul m x = nsmul m (c * x)`）把 `a` 搬進 `nsmul` 裡，再用結合律與 `mul_npow`（`x * xⁿ = xⁿ⁺¹`）。
- `hY`：`b · T(n, k+1) = Y(k)`。這裡要分兩種情況（`cases Nat.lt_or_ge k n`：`k < n` 或 `k ≥ n`）：
  - `k < n`：`bⁿ⁻⁽ᵏ⁺¹⁾ · b = bⁿ⁻ᵏ`，因為 `n − k = (n − (k+1)) + 1`（自然數減法在 `k < n` 時才成立，這就是為什麼要分情況），用 `omega` 證這個算術事實。
  - `k = n`：`C(n, n+1) = 0`，兩邊都是 0。

```lean
    have hb0 : b * term a b n 0 = npow b (n + 1) := by
      -- …（省略）
    have ht0 : term a b (n + 1) 0 = npow b (n + 1) := by
      -- …（省略）
    -- Pascal：`T(n+1, k+1) = X k + Y k`
    have htk : ∀ k, term a b (n + 1) (k + 1) = X k + Y k := fun k => by
      show nsmul (choose (n + 1) (k + 1)) (npow a (k + 1) * npow b (n + 1 - (k + 1))) = _
      rw [choose_succ_succ, nsmul_add, Nat.succ_sub_succ]
    -- `Y` 的最後一項是 0
    have hYn : sumRange Y (n + 1) = sumRange Y n := by
      rw [sumRange_succ]
      show _ + nsmul (choose n (n + 1)) _ = _
      rw [choose_eq_zero_of_lt (Nat.lt_succ_self n), nsmul_zero, add_zero]
```

- `hb0`、`ht0`：兩個首項（`k = 0`）都等於 `bⁿ⁺¹`。
- `htk`：**整個證明的核心**——Pascal 規則 `C(n+1,k+1) = C(n,k) + C(n,k+1)` 搭配 `nsmul_add`（`(m+n)·x = m·x + n·x`），把右邊的第 `k+1` 項拆成 `X(k) + Y(k)`。
- `hYn`：`Y(n)` 含 `C(n, n+1) = 0`，所以 `Σ_{k<n+1} Y = Σ_{k<n} Y`。

**組裝**：

```lean
    have hA : a * sumRange (term a b n) (n + 1) = sumRange X (n + 1) := by
      rw [mul_sumRange]; exact sumRange_congr (fun k _ => hX k)
    have hB : b * sumRange (term a b n) (n + 1) = npow b (n + 1) + sumRange Y n := by
      rw [sumRange_shift, left_distrib, mul_sumRange, hb0]
      congr 1
      exact sumRange_congr (fun k hk => hY k (by omega))
    have hR : sumRange (term a b (n + 1)) (n + 1 + 1)
        = npow b (n + 1) + (sumRange X (n + 1) + sumRange Y (n + 1)) := by
      rw [sumRange_shift, ht0, ← sumRange_add]
      congr 1
      exact sumRange_congr (fun k _ => htk k)
    rw [hL, ih, hA, hB, hR, hYn]
    grind
```

- `hA`：`mul_sumRange` 把常數乘進和裡（`c·Σf = Σ c·f`），`sumRange_congr` 說「每一項都相等，和就相等」，逐項套用 `hX`。
- `hB`：`sumRange_shift` 把首項拆出來（`Σ_{k<n+1} f k = f 0 + Σ_{k<n} f (k+1)`），這就是紙筆證明裡的「指標平移」。`congr 1` 的意思是「兩邊都是 `□ + △` 的形狀，前一部分已經一樣了，只要證明後一部分相等」。
- `hR`：右邊同樣拆首項，再用 `← sumRange_add`（`Σ(f+g) = Σf + Σg` 反方向）合併成 `Σ(X+Y)`，逐項套 `htk`。
- 最後一行 `rw [hL, ih, hA, hB, hR, hYn]` 把所有零件代入，目標變成
  `ΣX + (bⁿ⁺¹ + ΣY) = bⁿ⁺¹ + (ΣX + ΣY)` 這種只差加法交換、結合的式子，交給 `grind`（第 5 章橋接過的自動化 tactic）處理。

### 定理：`Minilib.Binomial.succ_mul_choose`

- **Lean 敘述**：

```lean
theorem succ_mul_choose : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
```

- **白話翻譯**：對所有自然數 `n`、`k`，`(k+1)·C(n+1, k+1) = (n+1)·C(n, k)`。這是**吸收恆等式**：左邊係數 `k+1` 被「吸收」進二項式係數，換成 `n+1`。例如 `n = 3, k = 1`：`2·C(4,2) = 2·6 = 12`，`4·C(3,1) = 4·3 = 12`。

- **證明思路**：對 `n` 歸納，並分 `k = 0` 與 `k ≥ 1`。
  - `n = 0`：`k = 0` 時兩邊都是 1；`k ≥ 1` 時兩邊的二項式係數都是 0。
  - `n+1, k = 0`：要證 `1·C(n+2, 1) = (n+2)·1`。Pascal 拆開 `C(n+2,1) = C(n+1,0) + C(n+1,1) = 1 + C(n+1,1)`，而歸納假設給 `C(n+1,1) = n+1`。
  - `n+1, k+1`（一般情形）：把左邊 `(k+2)·C(n+2,k+2)` 用 Pascal 拆成 `(k+2)·C(n+1,k+1) + (k+2)·C(n+1,k+2)`，其中 `(k+2)·C(n+1,k+1) = (k+1)·C(n+1,k+1) + C(n+1,k+1)`。對 `(k+1)·C(n+1,k+1)` 和 `(k+2)·C(n+1,k+2)` 各用一次歸納假設，再把 `C(n+1,k+1)` 也用 Pascal 拆開，最後就是一個線性等式。

- **Lean 證明逐段解說**：

這個定理沒有用 `by induction`，而是像定義函式一樣用**模式比對寫遞迴證明**。在 Lean 裡，「證明」就是一個值，所以定理可以呼叫自己（`succ_mul_choose n k`），只要參數變小，這就等於歸納法。

```lean
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [choose_eq_zero_of_lt (show 1 < k + 2 by omega), choose_eq_zero_of_lt (Nat.succ_pos k), Nat.mul_zero, Nat.mul_zero]
```

`(0, 0)` 直接計算（`rfl`：兩邊依定義算出來一樣）。`(0, k+1)`：`C(1, k+2) = 0` 且 `C(0, k+1) = 0`，兩邊都乘到 0。

```lean
  | n + 1, 0 => by
    rw [choose_succ_succ, choose_zero_right]
    have h := succ_mul_choose n 0
    rw [choose_zero_right] at h
    omega
```

`have h := succ_mul_choose n 0` 就是「呼叫歸納假設」，得到 `1 * C(n+1, 1) = (n+1) * 1`。`rw … at h` 是在假設 `h` 裡做改寫（而不是在目標裡）。剩下的是線性算術，`omega` 解決。

```lean
  | n + 1, k + 1 => by
    rw [choose_succ_succ (n + 1) (k + 1), Nat.mul_add,
      show (k + 1 + 1) * choose (n + 1) (k + 1)
        = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) by rw [Nat.succ_mul],
      succ_mul_choose n k, succ_mul_choose n (k + 1), choose_succ_succ n k]
    rw [Nat.succ_mul (n + 1), Nat.mul_add]
    omega
```

一行一行對應紙筆證明：
1. `choose_succ_succ (n + 1) (k + 1)`：Pascal 拆開左邊的 `C(n+2, k+2)`；`Nat.mul_add` 分配 `(k+2)`。
2. `show … by rw [Nat.succ_mul]`：在 `rw` 清單裡**當場證一個小等式**再拿來改寫，把 `(k+2)·C` 寫成 `(k+1)·C + C`。
3. `succ_mul_choose n k`、`succ_mul_choose n (k + 1)`：兩次遞迴呼叫（歸納假設）。
4. `choose_succ_succ n k`：把剩下的 `C(n+1, k+1)` 拆成 `C(n,k) + C(n,k+1)`。
5. 把右邊 `(n+2)·(…)` 也展開，最後 `omega` 收尾。`omega` 只會線性算術，但它會把 `(n + 1) * choose n k` 這種「兩個未知數相乘」的式子當成一個整體來看待，所以大致上可以把它想成在解「`x + y + z = …`」這類的線性等式。

### 定理：`Minilib.Binomial.sum_nsmul_term`

- **Lean 敘述**：

```lean
theorem sum_nsmul_term (a b : R) (n : Nat) :
    sumRange (fun k => nsmul k (term a b (n + 1) k)) (n + 2)
      = nsmul (n + 1) (a * npow (a + b) n) := by
```

- **白話翻譯**：在交換環 `R` 裡，

  ```
  Σ_{k=0}^{n+1} k·C(n+1, k)·aᵏ·bⁿ⁺¹⁻ᵏ = (n+1)·a·(a + b)ⁿ
  ```

  左邊是二項展開式「每一項再乘上它的指標 `k`」之後的總和。當 `a = p`、`b = 1 − p` 時，右邊是 `(n+1)·p·1ⁿ = (n+1)p`——也就是 `n+1` 次試驗、成功率 `p` 的**二項分布期望值**。

- **證明思路**：
  1. `k = 0` 那一項乘上 0，直接丟掉；剩下的指標平移成 `j + 1`（`j` 從 0 到 `n`）。
  2. 對每一項：`(j+1)·C(n+1, j+1) = (n+1)·C(n, j)`（吸收恆等式），而 `aʲ⁺¹ = a·aʲ`，`bⁿ⁺¹⁻⁽ʲ⁺¹⁾ = bⁿ⁻ʲ`。所以第 `j+1` 項等於 `(n+1)·a·C(n,j)aʲbⁿ⁻ʲ`。
  3. 右邊用二項式定理把 `(a+b)ⁿ` 展開，再把 `(n+1)·a` 乘進和裡，兩邊逐項相等。

- **Lean 證明逐段解說**：

```lean
  rw [sumRange_shift, nsmul_zero, zero_add, binomial, nsmul_eq_mul, mul_sumRange,
    mul_sumRange]
  apply sumRange_congr
  intro j _
```

第一行做了證明思路的第 1、3 步：`sumRange_shift` 拆出 `k = 0` 項，`nsmul_zero`（`0·x = 0`）與 `zero_add` 把它消掉；`binomial` 把右邊 `(a+b)ⁿ` 換成展開式；`nsmul_eq_mul`（`m·x = (m·1)·x`）把 `(n+1)·(…)` 改成環裡的乘法，好讓兩次 `mul_sumRange` 把 `(n+1)·1` 和 `a` 都乘進和裡。接著 `apply sumRange_congr` 把「兩個和相等」化成「每一項相等」，`intro j _` 取出第 `j` 項。

```lean
  show nsmul (j + 1) (nsmul (choose (n + 1) (j + 1)) (npow a (j + 1) * npow b (n + 1 - (j + 1))))
    = nsmul (n + 1) 1 * (a * nsmul (choose n j) (npow a j * npow b (n - j)))
  rw [← nsmul_mul, succ_mul_choose, nsmul_mul, nsmul_eq_mul (n + 1),
    show n + 1 - (j + 1) = n - j by omega, ← mul_npow, mul_assoc, ← mul_nsmul, ← mul_nsmul]
```

`show` 把逐項目標展開成明確的樣子。接著：
- `← nsmul_mul`：`(j+1)·(C·x) = ((j+1)·C)·x`（自然數倍可以合併）；
- `succ_mul_choose`：**用上吸收恆等式**，`(j+1)·C(n+1,j+1)` 變成 `(n+1)·C(n,j)`；
- `nsmul_mul`、`nsmul_eq_mul (n + 1)`：再拆回 `(n+1)·1 * (C(n,j)·x)`；
- 指數化簡 `n+1−(j+1) = n−j`，`← mul_npow` 把 `aʲ⁺¹` 寫成 `a·aʲ`；
- 最後用結合律和 `← mul_nsmul` 把 `a` 從 `nsmul` 裡移到外面，兩邊形狀就一致了。

本章最後的 `sum_nsmul2_term` 是同一個手法的「二階版」（把 `k` 換成 `k(k−1)`，用二階吸收恆等式 `succ_succ_mul_choose`），是二項分布**變異數**計算的核心。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `choose_zero_right` | `C(n, 0) = 1` | 分 `n` 的兩種情況，各自 `rfl` |
| `choose_succ_succ` | Pascal 規則 `C(n+1,k+1) = C(n,k) + C(n,k+1)` | 就是定義，`rfl` |
| `choose_eq_zero_of_lt` | `n < k` ⇒ `C(n, k) = 0` | 模式比對遞迴，Pascal 拆開兩項都為 0 |
| `choose_self` | `C(n, n) = 1` | 對 `n` 歸納，`C(n, n+1) = 0` |
| `choose_symm` | 對稱性：`k ≤ n` ⇒ `C(n, k) = C(n, n − k)` | 模式比對遞迴，分 `j < n` 與 `j = n`，兩次遞迴呼叫 |
| `nsmul_zero`、`nsmul_one` | `0·x = 0`、`1·x = x` | 依定義 |
| `nsmul_add` | `(m+n)·x = m·x + n·x` | 對 `n` 歸納 |
| `mul_nsmul` | `c·(m·x) = m·(c·x)` | 對 `m` 歸納，用分配律 |
| `nsmul_eq_mul` | `m·x = (m·1)·x`（自然數倍等於乘上環裡的 `m`） | 對 `m` 歸納 |
| `nsmul_mul` | `(ab)·x = a·(b·x)` | 對 `a` 歸納，用 `nsmul_add` |
| `sumRange_succ` | `Σ_{k<n+1} f = Σ_{k<n} f + f n` | 定義，`rfl` |
| `sumRange_shift` | 首項拆出：`Σ_{k<n+1} f k = f 0 + Σ_{k<n} f(k+1)` | 對 `n` 歸納 |
| `sumRange_add` | `Σ(f + g) = Σf + Σg` | 對 `n` 歸納，最後 `grind` 整理 |
| `mul_sumRange` | `c·Σf = Σ c·f` | 對 `n` 歸納，分配律 |
| `sumRange_congr` | 前 `n` 項逐項相等 ⇒ 和相等 | 對 `n` 歸納 |
| `geom_sum` | 等比數列：`(1 − r)·Σ_{k<n} rᵏ = 1 − rⁿ` | 對 `n` 歸納，拆最後一項後 `grind` |
| `mul_npow` | `x·xⁿ = xⁿ⁺¹` | `npow_succ` 加交換律 |
| `one_npow` | `1ⁿ = 1` | 對 `n` 歸納 |
| `sum_choose` | `Σ_{k=0}^{n} C(n,k)·1 = (1+1)ⁿ`，即 `Σ C(n,k) = 2ⁿ` | 二項式定理代 `a = b = 1` |
| `succ_succ_mul_choose` | 二階吸收：`(k+2)(k+1)·C(n+2,k+2) = (n+2)(n+1)·C(n,k)` | 吸收恆等式用兩次 |
| `sum_nsmul2_term` | `Σ k(k−1)·C(n+2,k)·aᵏbⁿ⁺²⁻ᵏ = (n+2)(n+1)·a²·(a+b)ⁿ` | 拆掉前兩項（係數為 0），逐項用二階吸收與二項式定理 |

補充：`geom_sum` 寫成「`(1 − r)` 乘上和」而不是 `Σ rᵏ = (1 − rⁿ)/(1 − r)`，是因為一般交換環裡沒有除法；這種「無除法形式」在 `r = 1` 時也成立（兩邊都是 0）。

## 本章值得注意的 Lean 寫法

- **用模式比對寫遞迴證明**：`choose_eq_zero_of_lt`、`choose_symm`、`succ_mul_choose` 都寫成

  ```lean
  theorem choose_symm : ∀ {n k : Nat}, k ≤ n → choose n k = choose n (n - k)
    | n, 0, _ => …
    | 0, _ + 1, h => absurd h (by omega)
    | n + 1, j + 1, h => by …
  ```

  每個 `|` 是一種情況，右邊是該情況的證明；在證明裡呼叫自己（例如 `choose_symm (show j ≤ n by omega)`）就相當於使用歸納假設。這比 `induction` 更彈性，例如可以同時對 `n`、`k` 分情況，也可以一次呼叫兩個不同的「較小情形」。`{n k : Nat}` 用大括號表示**隱式參數**（呼叫時 Lean 自己推斷）。
- **`absurd h (by omega)`**：`h : j + 1 ≤ 0` 是不可能的；`absurd` 的意思是「`h` 和它的否定同時成立，矛盾，所以什麼都能推出」。
- **`show 目標`**：把目標換成**定義上相等**的另一種寫法。本章常用它把 `sumRange`、`term`、`nsmul` 展開一層，讓 `rw` 能看到裡面的東西。
- **`let X : Nat → R := fun k => …`**：在證明中定義區域變數。`fun k => …` 是匿名函式（像 Python 的 `lambda k: …`）。
- **`rw [show A = B by tac]`**：在改寫清單裡當場證明一個小等式並使用它，不用另外寫 `have`。
- **`rw [← 引理]`**：箭頭 `←` 代表「由右往左」改寫。
- **`rw [...] at h`**：改寫假設 `h` 而不是目標。
- **`congr 1`**：目標是 `f x = f y` 的形狀時，化成 `x = y`；`1` 表示只往下拆一層。
- **`cases h with | inl h1 => … | inr h2 => …`**：`h : A ∨ B` 時分兩種情況討論（`inl` 是左邊 `A`、`inr` 是右邊 `B`）。
- **`cases n <;> rfl`**：`<;>` 表示「對前一個 tactic 產生的**每一個**子目標都執行後面的 tactic」。
- **`grind`**：在 `sumRange_add`、`geom_sum`、`binomial` 的最後用來處理只差交換律、結合律、消去的環恆等式（第 5 章）。
- **`/-! … -/`**：這種註解是「段落標題」型的文件註解，用來把檔案分節，不屬於任何定義。

## 小結

本章不用階乘、不用除法，只靠 Pascal 遞迴就在任意交換環上證出二項式定理、二項式係數和 `2ⁿ`、等比數列求和，以及吸收恆等式與二項分布期望值／變異數的代數核心。`nsmul` 與 `sumRange` 這兩個工具也一併定義好。直接 `import Minilib.Binomial` 的模組有：第 7 章 `NumberTheory`、第 22 章 `ChooseIdent`（更多組合恆等式）、第 40 章 `PowerSeries`、第 124 章 `BernoulliProc`、第 162 章 `DiscreteProb`（用 `sum_nsmul_term`、`sum_nsmul2_term` 算二項分布的期望與變異數）、第 180 章 `RootsSum`。
