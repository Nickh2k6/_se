# 第 7 章　NumberTheory：初等數論

> 原始檔：`Minilib/NumberTheory.lean`（約 749 行）　依賴：`Logic`（第 2 章）、`Binomial`（第 6 章）　新增公理：無（會用到第 2 章的排中律 `em`）

## 本章重點

這是全書第一個「大型」數學章節，在自然數與整數上證明了大學離散數學／數論課的經典結果：

- **質數有無限多個**（`exists_prime_gt`，Euclid 的 `n! + 1` 論證）；
- **Euclid 引理**（`euclid_lemma`）與 **`x² = p·y²` 沒有正整數解**（`no_sqrt_prime`，√p 是無理數的算術核心）；
- **費馬小定理**（`fermat_little`：`p ∣ aᵖ − a`），用第 6 章的二項式定理證；
- **算術基本定理**：質因數分解存在（`exists_prime_factorization`）且唯一（`prime_factorization_unique`）；
- **Bézout 恆等式**（`bezout`）與兩個模數的**中國剩餘定理**（`crt`）；
- **Wilson 定理**（`wilson`：`(p − 1)! ≡ −1 (mod p)`）；
- **Euler 定理**（`euler`：`a^φ(n) ≡ 1 (mod n)`）。

本章的招牌定理精講挑三個：`exists_prime_gt`、`fermat_little`、`wilson`。整除符號 `∣`、`gcd`、`%` 等基本工具直接沿用 Lean core，本章自己定義的只有質數 `Prime`、階乘 `fact` 等少數東西。後面有十個模組直接 `import` 本章（Fibonacci、Wilson 逆定理、Mersenne 質數、二平方和……），它是全書數論部分的地基。

## 數學背景

### 整除、質數、gcd

- `a ∣ b`（「`a` 整除 `b`」）：存在 `c` 使得 `b = a·c`。注意 `∣` 是特殊的直線符號（輸入 `\mid`），不是鍵盤上的 `|`。在 Lean core 裡，`a ∣ b` 的定義正是 `∃ c, b = a * c`，所以證明 `a ∣ b` 可以直接給出那個 `c`，例如 `⟨y * y, …⟩`。
- **質數**：`p ≥ 2`，而且 `p` 的因數只有 `1` 和 `p`。
- `gcd(a, b)`：最大公因數。`gcd(a, n) = 1` 稱為 `a` 與 `n` **互質**（coprime）。
- `a % n`：`a` 除以 `n` 的餘數。`a ≡ b (mod n)`（「`a` 與 `b` 模 `n` 同餘」）意思是 `n ∣ a − b`，也就是兩者除以 `n` 的餘數相同。

### 幾個經典定理的直覺

- **Euclid 引理**：質數 `p` 整除 `a·b`，就一定整除 `a` 或 `b`。證法：`gcd(p, a)` 是 `p` 的因數，所以只能是 `1` 或 `p`。若是 `p`，那 `p ∣ a`；若是 `1`（互質），則 `p ∣ ab` 推得 `p ∣ b`（這一步借用 Lean core 現成的引理）。
- **無窮遞降法**（infinite descent）：要證「`x² = p·y²` 沒有 `y ≠ 0` 的解」，假設有解，就能造出一組更小的解，一直變小下去——但自然數不能無限變小，矛盾。具體是：`p ∣ x²` ⇒ `p ∣ x`，令 `x = pk`，代入得 `y² = p·k²`，而 `y < x`。
- **費馬小定理**：`p` 是質數時，對任何整數 `a`，`aᵖ − a` 是 `p` 的倍數。例如 `p = 5, a = 2`：`32 − 2 = 30`，確實被 5 整除。證明的關鍵是 `(a + 1)ᵖ` 用二項式定理展開時，中間的係數 `C(p, k)`（`0 < k < p`）都是 `p` 的倍數，所以 `(a+1)ᵖ ≡ aᵖ + 1`。
- **Wilson 定理**：`(p − 1)! ≡ −1 (mod p)`。例如 `p = 7`：`6! = 720 = 7·103 − 1`。直覺：模 `p` 時，`2, 3, …, p − 2` 每個數都有唯一的「反元素」（相乘 ≡ 1 的數），而且反元素不是自己。把它們兩兩配對相乘，全部乘起來 ≡ 1；剩下 `1 · (p − 1) ≡ −1`。
- **Euler 定理**：把費馬小定理推廣到一般的模數 `n`。`φ(n)`（Euler φ 函數）是 `0, 1, …, n−1` 裡與 `n` 互質的數的個數。若 `gcd(a, n) = 1`，則 `a^φ(n) ≡ 1 (mod n)`。證法：把這些互質的數全部乘上 `a` 再取模，只是把它們重新排列，所以乘積不變；但乘積又等於 `a^φ(n)` 乘以原乘積，消去後得證。
- **Bézout 恆等式**：存在整數 `x, y` 使 `x·a + y·b = gcd(a, b)`。這來自輾轉相除法。它是「模反元素存在」與「中國剩餘定理」的工具。
- **中國剩餘定理**（Chinese Remainder Theorem, CRT）：「韓信點兵」——若 `m, n` 互質，則「除以 `m` 餘 `a`、除以 `n` 餘 `b`」的數一定存在。

## 定義與符號

### `Prime`：質數

```lean
/-- **質數**：`p ≥ 2`，且只有 `1` 與 `p` 兩個因數。 -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p
```

`Prime p` 的型別是 `Prop`（命題），它是一個「且」：左邊 `hp.left` 是 `2 ≤ p`，右邊 `hp.right` 是「每個因數 `m` 都是 1 或 `p`」。本章大量使用 `hp.left`、`hp.right` 取出這兩半。

### `fact`：階乘

```lean
/-- 階乘 `n! = 1·2·⋯·n`。 -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
```

### `intCommRing`：整數是交換環

```lean
/-- 整數是本庫意義下的交換環（欄位用 Lean core 的 `Int` 引理填入）。 -/
instance intCommRing : CommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  -- …（省略）
  zero_ne_one := by decide
  mul_comm := Int.mul_comm
```

第 6 章的二項式定理是對「本庫的 `CommRing`」證的。為了把它用在 Lean 內建的整數 `Int` 上，必須先宣告 `Int` 是 `CommRing` 的**實例**（instance）：把第 3 章 `CommRing` 要求的每一條公理，用 Lean core 現成的 `Int` 定理填進去。之後 `binomial x 1 (m + 1)` 就能直接用在 `x : Int` 上。配套的 `npow_int`、`nsmul_int` 證明本庫的 `npow`／`nsmul` 和 core 的 `^`／乘法一致。

### `prodL`：串列乘積

```lean
/-- 串列的乘積。 -/
def prodL : List Nat → Nat
  | [] => 1
  | a :: l => a * prodL l
```

`List Nat` 是自然數串列（像 Python 的 list）。`[]` 是空串列，`a :: l` 是「第一個元素是 `a`，後面接著串列 `l`」。算術基本定理用串列表示「一串質數」。

### `prodSel`、`eraseSel`：依條件挑選的乘積（Wilson 定理用）

```lean
/-- 由布林謂詞選出的乘積：`∏_{k < n, s k} k`。 -/
def prodSel (s : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => (if s n then n else 1) * prodSel s n

/-- 從謂詞拿掉 `a`。 -/
def eraseSel (s : Nat → Bool) (a : Nat) : Nat → Bool := fun x => s x && x != a
```

- `s : Nat → Bool` 是「選擇器」，`s k = true` 表示 `k` 被選中。`prodSel s n` 把 `0..n−1` 中被選中的數乘起來（沒被選中的乘 1，等於不算）。這是用函式表示「集合」的技巧。
- `eraseSel s a` 是新的選擇器：原本選中、而且不等於 `a`（`&&` 是布林「且」，`!=` 是布林「不等於」）。也就是「從集合裡拿掉 `a`」。

### `invMod`：模 `p` 反元素

```lean
/-- 模 `p` 反元素（由費馬小定理）：`x⁻¹ = xᵖ⁻² mod p`。 -/
def invMod (p x : Nat) : Nat := x ^ (p - 2) % p
```

由費馬小定理 `x^(p−1) ≡ 1`，所以 `x · x^(p−2) ≡ 1`，`x^(p−2)` 就是 `x` 的反元素。

### `coprimeList`、`totient`：Euler φ 函數

```lean
/-- 小於 `n` 且與 `n` 互質的數（由小到大）。 -/
def coprimeList (n : Nat) : List Nat := (List.range n).filter (fun k => Nat.gcd k n == 1)

/-- **Euler φ 函數**：`φ(n) = #{k < n | gcd(k, n) = 1}`。 -/
def totient (n : Nat) : Nat := (coprimeList n).length
```

`List.range n` 是 `[0, 1, …, n−1]`；`.filter` 只留下滿足條件的（像 Python 的 `[k for k in range(n) if gcd(k, n) == 1]`）；`.length` 是長度。

## 招牌定理精講

### 定理：`Minilib.NumberTheory.exists_prime_gt`

- **Lean 敘述**：

```lean
theorem exists_prime_gt (n : Nat) : ∃ p, n < p ∧ Prime p := by
```

- **白話翻譯**：對任何自然數 `n`，都存在一個比 `n` 大的質數 `p`。也就是**質數有無限多個**——不管你說到多大的數，後面總還有質數。

- **證明思路**（Euclid）：
  1. 看 `n! + 1`，它 ≥ 2，所以有一個質因數 `p`（引理 `exists_prime_dvd`）。
  2. 假設 `p ≤ n`。那麼 `p` 是 `1, 2, …, n` 之一，所以 `p ∣ n!`。
  3. `p` 同時整除 `n!` 與 `n! + 1`，所以整除它們的差 `1`，於是 `p = 1`，與 `p ≥ 2` 矛盾。故 `p > n`。

- **Lean 證明逐段解說**：

```lean
  have h2 : 2 ≤ fact n + 1 := by have := fact_pos n; omega
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (fact n + 1) h2
```

`fact_pos n` 說 `n! > 0`，`have := …` 把它放進假設（沒取名字時 Lean 叫它 `this`），`omega` 推出 `n! + 1 ≥ 2`。`obtain ⟨p, hp, hpd⟩ := …` 把「存在 `p` 使得 `Prime p ∧ p ∣ n!+1`」拆開，取得具體的 `p` 和兩個事實（對應步驟 1）。

```lean
  refine ⟨p, Nat.lt_of_not_le fun hpn => ?_, hp⟩
```

`refine` 讓我們給出答案的「骨架」，用 `?_` 留下待證的洞。這裡說：我要的質數就是 `p`；`n < p` 用 `Nat.lt_of_not_le`（「不是 `p ≤ n`，所以 `n < p`」）證，`fun hpn => ?_` 表示「假設 `hpn : p ≤ n`，要推出矛盾」；`Prime p` 已經有 `hp`。

```lean
  have hdf : p ∣ fact n := dvd_fact (by have := hp.left; omega) hpn
  have h1 : p ∣ 1 := (Nat.dvd_add_right hdf).mp hpd
  have := hp.left
  rw [Nat.dvd_one.mp h1] at this
  omega
```

- `dvd_fact`（本章引理：`1 ≤ m ≤ n ⇒ m ∣ n!`）給出 `p ∣ n!`（步驟 2）。
- `Nat.dvd_add_right hdf` 是 core 的引理：已知 `p ∣ n!` 時，「`p ∣ n! + 1`」若且唯若「`p ∣ 1`」。`.mp` 取「⇒」方向，得到 `p ∣ 1`。
- `Nat.dvd_one.mp h1` 給出 `p = 1`，代入 `2 ≤ p` 得 `2 ≤ 1`，`omega` 判定矛盾（步驟 3）。

其中用到的 `exists_prime_dvd`（每個 `n ≥ 2` 都有質因數）本身用的是**強歸納法**（`induction n using Nat.strongRecOn`）：若 `n` 是質數就取自己；否則用排中律 `em` 得到一個真因數 `m`（`m ≠ 1, m ≠ n`），`m < n`，對 `m` 套歸納假設。

### 定理：`Minilib.NumberTheory.fermat_little`

- **Lean 敘述**：

```lean
theorem fermat_little {p : Nat} (hp : Prime p) (a : Nat) : (p : Int) ∣ (a : Int) ^ p - a := by
```

- **白話翻譯**：`p` 是質數（`hp`），`a` 是任意自然數。則 `p` 整除 `aᵖ − a`。這裡把 `p`、`a` 都轉成整數 `(p : Int)`、`(a : Int)` 來算，因為自然數的減法在結果為負時會被截成 0（例如 `2 - 5 = 0`），整數就沒有這個問題。（其實 `aᵖ ≥ a` 不會出現負數，但用整數寫比較乾淨。）

- **證明思路**：對 `a` 歸納。
  1. `a = 0`：`0ᵖ − 0 = 0`，任何數都整除 0。
  2. 由 `a` 推到 `a + 1`：關鍵引理 `add_one_pow_prime` 說 `(a + 1)ᵖ = aᵖ + 1 + M`，其中 `p ∣ M`。於是

     ```
     (a+1)ᵖ − (a+1) = M + (aᵖ − a)
     ```

     `p ∣ M`，且由歸納假設 `p ∣ aᵖ − a`，所以 `p` 整除兩者之和。

  `add_one_pow_prime` 的證明：用二項式定理展開 `(x + 1)ᵖ = Σ_{k=0}^{p} C(p,k)·xᵏ`；`k = 0` 那項是 1，`k = p` 那項是 `xᵖ`，中間的 `M = Σ_{0<k<p} C(p,k)xᵏ` 每一項的係數都是 `p` 的倍數（`prime_dvd_choose`）。而 `prime_dvd_choose` 又用吸收恆等式 `k·C(p,k) = p·C(p−1,k−1)`：`p` 整除左邊，由 Euclid 引理整除 `k` 或 `C(p,k)`；但 `0 < k < p`，`p` 不可能整除 `k`。

- **Lean 證明逐段解說**：

先看關鍵引理 `add_one_pow_prime` 的骨架：

```lean
theorem add_one_pow_prime {p : Nat} (hp : Prime p) (x : Int) :
    ∃ M, (p : Int) ∣ M ∧ (x + 1) ^ p = x ^ p + 1 + M := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.left; omega⟩
  have hb := binomial x 1 (m + 1)
  rw [sumRange_shift, sumRange_succ] at hb
  refine ⟨sumRange (fun k => term x 1 (m + 1) (k + 1)) m, ?_, ?_⟩
  · apply dvd_sumRange
    intro k hk
    show (↑(m + 1) : Int) ∣ nsmul (choose (m + 1) (k + 1)) (npow x (k + 1) * npow 1 (m + 1 - (k + 1)))
    rw [nsmul_int]
    exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (prime_dvd_choose hp (by omega) (by omega)))
      (Int.dvd_mul_right _ _)
  · -- …（省略：首項 = 1、末項 = xᵖ，最後 grind）
```

- `obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := …`：一個常見技巧。先證明「`p` 可以寫成 `m + 1`」，`rfl` 這個樣式的意思是「直接把 `p` 全部**代換**成 `m + 1`」。這樣 `p` 就有 `m + 1` 的形狀，可以配合 `sumRange` 的遞迴定義展開。
- `binomial x 1 (m + 1)`：第 6 章的二項式定理，得到 `(x+1)ᵖ = Σ_{k=0}^{p} term`。`sumRange_shift` 拆出首項、`sumRange_succ` 拆出末項，剩下中間那段 `Σ_{k<m} term(k+1)`，就把它當 `M`。
- 第一個 `·`（子目標）：`p ∣ M`。`dvd_sumRange`（本章引理：每項都被 `d` 整除，和就被整除）化成逐項；每項是 `C(p, k+1) · (…)`，用 `prime_dvd_choose` 給出 `p ∣ C(p, k+1)`，`Int.natCast_dvd_natCast.mpr` 把自然數的整除搬到整數，再用 `Int.dvd_trans` 和 `Int.dvd_mul_right`（`a ∣ a * b`）串起來。

主定理：

```lean
  induction a with
  | zero =>
    have hp0 : p ≠ 0 := by have := hp.left; omega
    show (p : Int) ∣ (0 : Int) ^ p - 0
    rw [Int.zero_pow hp0]; exact Int.dvd_zero _
  | succ a ih =>
    obtain ⟨M, hM, hpow⟩ := add_one_pow_prime hp (a : Int)
    have e : ((a + 1 : Nat) : Int) ^ p - ((a + 1 : Nat) : Int) = M + ((a : Int) ^ p - a) := by
      rw [Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl, hpow]
      grind
    rw [e]
    exact Int.dvd_add hM ih
```

- `zero` 情形：`0ᵖ = 0`（需要 `p ≠ 0`，用 `Int.zero_pow`），`Int.dvd_zero` 說任何數整除 0。
- `succ` 情形：取得 `M`；等式 `e` 就是證明思路中的 `(a+1)ᵖ − (a+1) = M + (aᵖ − a)`。`Int.natCast_add` 把 `((a + 1 : Nat) : Int)` 化成 `(a : Int) + 1`，代入 `hpow` 後是純粹的環恆等式，交給 `grind`。最後 `Int.dvd_add`：`p ∣ M` 且 `p ∣ aᵖ − a`（歸納假設 `ih`）⇒ `p` 整除和。

### 定理：`Minilib.NumberTheory.wilson`

- **Lean 敘述**：

```lean
theorem wilson {p : Nat} (hp : Prime p) : (fact (p - 1) + 1) % p = 0 := by
```

- **白話翻譯**：`p` 是質數，則 `(p − 1)! + 1` 除以 `p` 餘 0，也就是 `p ∣ (p − 1)! + 1`，換句話說 `(p − 1)! ≡ −1 (mod p)`。

- **證明思路**：
  1. `p = 2`：`1! + 1 = 2`，直接計算。
  2. `p ≥ 3`：令 `S = {2, 3, …, p − 2}`，`X = ∏_{x∈S} x`。
  3. 對每個 `x ∈ S`，反元素 `x⁻¹ = x^(p−2) mod p` 也在 `S` 裡、不等於 `x`、而且 `(x⁻¹)⁻¹ = x`（`invMod_spec`）。所以 `S` 的元素可以兩兩配對 `{x, x⁻¹}`，每對乘積 ≡ 1，故 `X ≡ 1`（`prodSel_pairing`）。
  4. `(p − 1)! = (p − 1) · 1 · X`。
  5. 寫 `X = p·q + 1`，則 `(p−1)! + 1 = (p−1)(pq+1) + 1 = p·((p−1)q + 1)`，被 `p` 整除。

  `invMod_spec` 裡「反元素不等於自己」的論證：若 `x·x ≡ 1`，則 `p ∣ x² − 1 = (x − 1)(x + 1)`，由 Euclid 引理 `p ∣ x − 1` 或 `p ∣ x + 1`；但 `2 ≤ x ≤ p − 2` 時這兩個數都介於 1 和 `p − 1` 之間，不可能被 `p` 整除。

  `prodSel_pairing` 的論證（對 `N` 歸納，`S ⊆ [0, N)`）：看最大的可能元素 `N − 1`（Lean 裡是對 `N + 1` 看 `N`）。若它不在 `S` 中，直接用歸納假設；若在，就把它和它的反元素一起拿掉，剩下的集合仍然滿足配對條件，乘積 ≡ 1，再乘上這一對（≡ 1）。

- **Lean 證明逐段解說**：

```lean
  have hp2 := hp.left
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · have : p = 2 := by omega
    subst this; rfl
```

`rcases … with h3 | h3` 分成 `p < 3` 和 `p ≥ 3` 兩種情況。第一種配合 `p ≥ 2` 推出 `p = 2`；`subst` 把 `p` 全部換成 `2`，剩下 `(fact 1 + 1) % 2 = 0` 是具體計算，`rfl` 搞定（步驟 1）。

```lean
  let full : Nat → Bool := fun k => decide (1 ≤ k)
  let s : Nat → Bool := fun k => decide (2 ≤ k ∧ k ≤ p - 2)
  have hX : prodSel s p % p = 1 := by
    refine prodSel_pairing hp2 (invMod p) p s (fun x hx => ?_) (fun x hx => ?_)
    · simp only [s, decide_eq_true_eq] at hx; omega
    · simp only [s, decide_eq_true_eq] at hx
      obtain ⟨hr, hne, hinv⟩ := invMod_spec hp hx.1 hx.2
      refine ⟨?_, hne, hinv, mul_invMod hp (by omega) (by omega)⟩
      simp only [s, decide_eq_true_eq]; exact hr
```

- `full` 選 `k ≥ 1`（`1·2·⋯` 的範圍），`s` 選 `2 ≤ k ≤ p − 2`（就是集合 `S`）。`decide` 把一個可判定的命題轉成 `Bool`。
- `hX` 對應步驟 2、3：套用 `prodSel_pairing`，反元素函式用 `invMod p`。需要驗證兩件事：`S` 的元素都 `< p`；以及每個 `x ∈ S` 滿足四個配對條件（反元素在 `S` 中、不等於 `x`、反元素的反元素是 `x`、`x·x⁻¹ ≡ 1`），前三個來自 `invMod_spec`，第四個來自 `mul_invMod`。`simp only [s, decide_eq_true_eq] at hx` 把 `hx : s x = true` 展開成看得懂的 `2 ≤ x ∧ x ≤ p − 2`。

```lean
  have e1 : fact (p - 1) = (p - 1) * (1 * prodSel s p) := by
    rw [fact_eq_prodSel, show p - 1 + 1 = p by omega,
      prodSel_erase (s := full) (a := p - 1) (by simp only [full, decide_eq_true_eq]; omega)
        (by omega),
      prodSel_erase (s := eraseSel full (p - 1)) (a := 1)
        (by simp only [eraseSel, full, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
            omega) (by omega)]
    congr 2
    apply prodSel_congr
    -- …（省略：逐一檢查「≥ 1、≠ p−1、≠ 1」與「2 ≤ k ≤ p−2」是同一回事）
```

步驟 4。`fact_eq_prodSel` 把 `(p−1)!` 寫成 `prodSel full p`；第一次 `prodSel_erase` 把 `p − 1` 提出來，第二次把 `1` 提出來，剩下的選擇器是「`≥ 1` 且 `≠ p − 1` 且 `≠ 1`」，用 `prodSel_congr` 證明它和 `s` 在 `[0, p)` 上一致。`(s := full) (a := p - 1)` 是**具名引數**：指定隱式參數 `s`、`a` 的值，避免 Lean 猜錯。

```lean
  rw [e1, Nat.one_mul]
  have := Nat.div_add_mod (prodSel s p) p
  rw [hX] at this
  generalize prodSel s p / p = q at this
  rw [← this, Nat.mul_add, Nat.mul_one, Nat.add_assoc, show p - 1 + 1 = p by omega,
    Nat.mul_left_comm, show p * ((p - 1) * q) + p = p * ((p - 1) * q + 1) by
      rw [Nat.mul_add, Nat.mul_one]]
  exact Nat.mul_mod_right _ _
```

步驟 5。`Nat.div_add_mod X p` 是「`p * (X / p) + X % p = X`」，代入 `hX` 得 `p * (X / p) + 1 = X`。`generalize prodSel s p / p = q at this` 把 `X / p` 這個式子**換成一個新變數** `q`，讓式子變乾淨：`p * q + 1 = X`。然後一連串改寫把 `(p−1)·X + 1` 整理成 `p * ((p − 1) * q + 1)`，`Nat.mul_mod_right` 說 `p * k % p = 0`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `fact_pos` | `n! > 0` | 對 `n` 歸納 |
| `dvd_fact` | `1 ≤ m ≤ n` ⇒ `m ∣ n!` | 對 `n` 歸納，分 `m < n+1` 與 `m = n+1` |
| `exists_prime_dvd` | 每個 `n ≥ 2` 都有質因數 | 強歸納，用 `em` 分「是／不是質數」 |
| `prime_two` | 2 是質數 | 因數 `m` 滿足 `0 < m ≤ 2`，`omega` |
| `euclid_lemma` | 質數 `p ∣ ab` ⇒ `p ∣ a` 或 `p ∣ b` | `gcd(p, a)` 只能是 1 或 `p`，前者用 core 的 `Nat.Coprime.dvd_of_dvd_mul_left` |
| `no_sqrt_prime` | `p` 質數、`y ≠ 0` ⇒ `x·x ≠ p·y·y` | 對 `x` 強歸納（無窮遞降）：`x = pk` ⇒ `y² = pk²` 且 `y < x` |
| `no_sqrt_two` | `p·p ≠ 2·q·q`（`q ≠ 0`），√2 無理的核心 | `no_sqrt_prime` 取 `p = 2` |
| `choose_absorb` | 吸收恆等式（與第 6 章 `succ_mul_choose` 同內容） | 模式比對遞迴，最後 `grind` |
| `prime_dvd_choose` | `0 < k < p` ⇒ `p ∣ C(p, k)` | 吸收恆等式＋Euclid 引理，`p ∤ k` |
| `npow_int`、`nsmul_int`、`npow_one_left` | 本庫的冪／自然數倍與 core 的 `^`／乘法一致；`1ⁿ = 1` | 對次數歸納 |
| `dvd_sumRange` | 每項被 `d` 整除 ⇒ 有限和被 `d` 整除 | 對 `n` 歸納，`Int.dvd_add` |
| `add_one_pow_prime` | `(x+1)ᵖ = xᵖ + 1 + M`、`p ∣ M` | 二項式定理，拆首末項 |
| `prodL_perm` | 串列重排後乘積不變 | 對「重排」的證明 `List.Perm` 歸納（四種構造） |
| `exists_prime_factorization` | 每個 `n ≥ 1` 是一串質數之積 | 強歸納：取質因數 `p`，`n = p·m`，`m < n` |
| `prime_mem_of_dvd_prodL` | 質數整除一串質數之積 ⇒ 它在串列中 | 對串列遞迴，Euclid 引理 |
| `prime_factorization_unique` | 兩串質數乘積相等 ⇒ 互為重排（`List.Perm`） | 對第一串遞迴：首項 `p` 必在第二串，消去 `p` 後遞迴 |
| `bezout` | 存在整數 `x, y` 使 `x·a + y·b = gcd(a, b)` | 對 `a` 強歸納（輾轉相除 `gcd(a,b) = gcd(b % a, a)`），`grind` |
| `crt` | `gcd(m,n) = 1` ⇒ 存在 `x` 同時 `≡ a (mod m)`、`≡ b (mod n)` | 取 `x = a·v·n + b·u·m`（`u·m + v·n = 1`），`grind` 驗算 |
| `fermat_mod` | `p ∤ x` ⇒ `x^(p−1) % p = 1` | 費馬小定理 `p ∣ x(x^(p−1) − 1)`，Euclid 引理 |
| `prodSel_congr` | 選擇器在 `[0, n)` 一致 ⇒ 乘積相同 | 對 `n` 歸納 |
| `prodSel_erase` | `a` 被選中且 `a < n` ⇒ `∏ = a · ∏(拿掉 a)` | 對 `n` 遞迴，分 `a < n` 與 `a = n` |
| `prodSel_pairing` | 集合在「反元素」下封閉、無不動點 ⇒ `∏ ≡ 1 (mod p)` | 對 `N` 遞迴，成對拿掉最大元素及其反元素 |
| `mul_invMod` | `1 ≤ x < p` ⇒ `x · invMod p x ≡ 1` | 費馬小定理（`fermat_mod`） |
| `invMod_spec` | `2 ≤ x ≤ p−2` ⇒ 反元素也在 `[2, p−2]`、`≠ x`、反元素的反元素是 `x` | 逐一排除 `y = 0, 1, p−1, x`；最後算 `xyz` 兩種方式 |
| `fact_eq_prodSel` | `n! = ∏_{1 ≤ k ≤ n} k` | 對 `n` 歸納，`simp` |
| `mem_coprimeList` | `k ∈ coprimeList n ↔ k < n ∧ gcd(k, n) = 1` | `simp` |
| `exists_inv_mod` | `gcd(a, n) = 1`、`n ≥ 2` ⇒ 存在 `b` 使 `a·b ≡ 1 (mod n)` | Bézout，取 `b = x mod n` |
| `coprime_prodL` | 每個都與 `n` 互質 ⇒ 乘積與 `n` 互質 | 對串列遞迴，core 的 `Nat.Coprime.mul_left` |
| `prodL_map_mul_mod` | `∏(a·k mod n) ≡ a^長度 · ∏k (mod n)` | 對串列遞迴 |
| `perm_coprimeList` | `k ↦ a·k mod n` 是 `coprimeList n` 的排列 | 用模反元素 `b` 構造反函數；沒有重複＋兩邊元素相同 ⇒ 重排 |
| `euler` | **Euler 定理**：`gcd(a,n) = 1` ⇒ `n ∣ a^φ(n) − 1` | 小 `n` 另外處理；乘積 `P` 滿足 `a^φ·P ≡ P`，用 Bézout 消去 `P` |
| `euler_mod` | `n ≥ 2` 時的取模版本：`a^φ(n) % n = 1` | 由 `euler` 換算 |
| `length_filter_ne_zero` | `[0, m)` 中非零的數有 `m − 1` 個 | 對 `m` 遞迴 |
| `totient_prime` | `φ(p) = p − 1` | `0 < k < p` 都與 `p` 互質，比較兩個 `filter` |
| `fermat_of_euler` | 費馬小定理是 Euler 定理的特例 | `φ(p) = p − 1` 代入 `euler` |

## 本章值得注意的 Lean 寫法

- **強歸納 `induction n using Nat.strongRecOn with | _ n ih => …`**：一般歸納只能用「`n − 1` 的情況」，強歸納的 `ih` 可以用在**所有比 `n` 小的數**上（`ih m (hm : m < n) …`）。質因數存在性、無窮遞降、Bézout 都需要它。
- **`em` 與 `by_contra`**：第 2 章的排中律 `em p : p ∨ ¬p` 與反證法。`cases em (Prime n) with | inl hp => … | inr hnp => …` 分「是質數／不是質數」討論。
- **`obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by …⟩`**：先證一個存在命題，再用 `rfl` 樣式把變數直接代換掉。
- **`rcases h with h1 | h2`**：和 `cases h with | inl h1 => … | inr h2 => …` 一樣，但寫法更短，也能一次拆多層（例如 `⟨⟨a, b⟩, c⟩`）。
- **`rintro ⟨k, hk, rfl⟩`**：`intro` 加上 `rcases` 的合體，邊引入假設邊拆開。
- **`subst h`**：`h : x = 某式` 時，把所有 `x` 替換掉，並移除 `x`。
- **`generalize e = q at h`**：把某個複雜式子 `e` 換成新變數 `q`（Wilson 證明裡用來把 `X / p` 命名成 `q`）。
- **`cases hsN : s N with | false => … | true => …`**：對布林值 `s N` 分情況，同時把「`s N = false`／`true`」記在假設 `hsN` 裡。
- **`by_cases hk0 : k = 0`**：分「`k = 0`」和「`k ≠ 0`」兩種情況。
- **`rwa [h] at this`**：`rw` 之後再 `assumption`（從現有假設中找一個剛好是目標的）。
- **`h ▸ e`**：用等式 `h` 改寫證明 `e` 的型別（`totient_prime` 中 `h ▸ Nat.gcd_dvd_left k p`）。
- **`exact_mod_cast`**：處理自然數與整數之間的「型別轉換」（cast）。`(a : Int)` 會被顯示成 `↑a`；`exact_mod_cast` 能自動把 `↑(a + b)` 與 `↑a + ↑b` 之類的東西對齊。
- **`congrArg f h`**：從 `h : a = b` 得到 `f a = f b`（`euler` 中用來把自然數等式轉成整數等式）。
- **`refine ⟨…, ?_, ?_⟩ <;> grind`**：`crt` 一次給出答案骨架，兩個洞都交給 `grind` 驗算。
- **`.elim id id`**：`(euclid_lemma hp hdvd).elim id id`：`h : A ∨ A` 時，兩邊都直接取出 `A`。
- **`List.Perm`**：Lean core 的「兩串列互為重排」關係。`induction h with | nil | cons | swap | trans` 是對「重排是怎麼構造出來的」做歸納。

## 小結

本章用大約 750 行，從質數的定義一路證到費馬小定理、Wilson 定理、Euler 定理與算術基本定理，而且除了第 2 章的排中律外沒有加任何公理。其中費馬小定理的證法很有特色：它把第 6 章的二項式定理經由 `intCommRing` 實例搬到整數上使用。直接 `import Minilib.NumberTheory` 的模組有：第 8 章 `WilsonIff`（Wilson 定理的逆命題）、第 9 章 `Fibonacci`、第 10 章 `Nicomachus`、第 15 章 `Sqrt`（用 `no_sqrt_prime` 證 √p 無理）、第 20 章 `FermatNumbers`、第 24 章 `RationalRoot`、第 25 章 `Mersenne`、第 31 章 `TwoSquares`、第 37 章 `FiniteGroup`、第 101 章 `EIrrational`。
