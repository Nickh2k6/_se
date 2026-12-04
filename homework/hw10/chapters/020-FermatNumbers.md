# 第 20 章　FermatNumbers：Fermat 數兩兩互質

> 原始檔：`Minilib/FermatNumbers.lean`（約 69 行）　依賴：`NumberTheory`（第 7 章）　新增公理：無

## 本章重點

這一章證明一個漂亮的數論事實：**任兩個不同的 Fermat 數都互質**（`fermat_coprime`）。Fermat 數是形如 `Fₙ = 2^(2ⁿ) + 1` 的數：`3, 5, 17, 257, 65537, …`。

證明的關鍵是一條乘積恆等式 `prodF_add_two`：**`F₀ · F₁ ⋯ Fₙ₋₁ + 2 = Fₙ`**。有了它，任何同時整除 `Fₘ`（`m < n`）和 `Fₙ` 的數，都整除差值 `2`；但 Fermat 數都是奇數，所以公因數只能是 `1`。

這個結果有個有名的推論（本檔沒有形式化，只是背景）：因為無限多個 Fermat 數兩兩互質，每個都有自己「專屬」的質因數，所以**質數有無限多個**（Pólya 的證明）。本檔只用自然數運算，沒有新公理，也沒有其他模組依賴它。

## 數學背景

### Fermat 數

Fermat 猜過所有 `Fₙ = 2^(2ⁿ) + 1` 都是質數。前五個 `F₀ = 3, F₁ = 5, F₂ = 17, F₃ = 257, F₄ = 65537` 確實是質數，但 Euler 發現 `F₅ = 4294967297 = 641 × 6700417` 不是。雖然猜錯了，Fermat 數仍有很多好性質，「兩兩互質」就是其中之一。

**互質**（coprime）：兩個整數的最大公因數（gcd，greatest common divisor）是 1，也就是除了 1 以外沒有共同的因數。

### 乘積恆等式

驗算小例子：`F₀ = 3`，`F₀ + 2 = 5 = F₁`；`F₀F₁ = 15`，`15 + 2 = 17 = F₂`；`F₀F₁F₂ = 255`，`255 + 2 = 257 = F₃`。

證明用歸納法。令 `x = 2^(2ⁿ)`，則 `Fₙ = x + 1`、`Fₙ₊₁ = 2^(2ⁿ⁺¹) + 1 = x² + 1`。假設 `F₀⋯Fₙ₋₁ = Fₙ − 2 = x − 1`，則

```
F₀⋯Fₙ = (x − 1)(x + 1) = x² − 1 = Fₙ₊₁ − 2。
```

### 互質的證明

設 `m < n`，`d = gcd(Fₘ, Fₙ)`。

1. `Fₘ` 是乘積 `F₀⋯Fₙ₋₁` 的一個因子，所以 `d ∣ Fₘ ∣ F₀⋯Fₙ₋₁`。（`a ∣ b` 讀作「`a` 整除 `b`」。）
2. `d ∣ Fₙ`，而 `Fₙ = F₀⋯Fₙ₋₁ + 2`，所以 `d ∣ 2`。
3. `d ∣ 2` ⇒ `d ∈ {1, 2}`；但 `Fₘ` 是奇數，`d = 2` 不可能整除它。所以 `d = 1`。

## 定義與符號

```lean
/-- Fermat 數 `2^(2ⁿ) + 1`。 -/
def fermat (n : Nat) : Nat := 2 ^ (2 ^ n) + 1
```

- `fermat n` 就是 `Fₙ`。`2 ^ (2 ^ n)` 是「2 的 (2 的 n 次方) 次方」。注意 Lean 的 `^` 是右結合，原始碼後面也會寫成 `2 ^ 2 ^ n`，意思相同。

```lean
/-- `F₀F₁⋯Fₙ₋₁`。 -/
def prodF : Nat → Nat
  | 0 => 1
  | n + 1 => prodF n * fermat n
```

- `prodF n` 是前 `n` 個 Fermat 數的乘積。空乘積 `prodF 0 = 1`；`prodF (n+1) = prodF n * Fₙ`。

本章用的 `Nat.gcd`（最大公因數）、`∣`（整除）都是 Lean core 內建的自然數工具。

## 招牌定理精講

### 定理：`NumberTheory.prodF_add_two`

- **Lean 敘述**：

```lean
theorem prodF_add_two (n : Nat) : prodF n + 2 = fermat n := by
```

- **白話翻譯**：對每個 `n`，`F₀F₁⋯Fₙ₋₁ + 2 = Fₙ`。

- **證明思路**：對 `n` 歸納。
  - `n = 0`：`1 + 2 = 3 = 2^1 + 1`，直接計算。
  - 歸納步：設 `x = 2^(2ⁿ)`，歸納假設 `prodF n + 2 = x + 1`，即 `prodF n = x − 1`。目標 `prodF n · (x + 1) + 2 = x² + 1`，代入即得 `(x − 1)(x + 1) + 2 = x² + 1`。

- **Lean 證明逐段解說**：

```lean
  induction n with
  | zero => rfl
```

`n = 0`：兩邊都能直接算出 `3`，`rfl`（定義上相等）即可。

```lean
  | succ n ih =>
    unfold fermat at *
    show prodF n * (2 ^ 2 ^ n + 1) + 2 = 2 ^ 2 ^ (n + 1) + 1
    rw [Nat.pow_succ, Nat.pow_mul]
```

歸納步。`unfold fermat at *` 把目標和所有假設（`*` 代表「所有地方」）裡的 `fermat` 展開。`show` 把 `prodF (n+1)` 依定義寫成 `prodF n * (…)`。接著兩個 Lean core 的改寫：

- `Nat.pow_succ`：`b ^ (n+1) = b ^ n * b`，把 `2 ^ (n+1)` 變成 `2 ^ n * 2`；
- `Nat.pow_mul`：`a ^ (m * n) = (a ^ m) ^ n`，把 `2 ^ (2 ^ n * 2)` 變成 `(2 ^ 2 ^ n) ^ 2`。

現在右邊是 `x² + 1` 的形狀了（`x = 2 ^ 2 ^ n`）。

```lean
    generalize 2 ^ 2 ^ n = x at *
    have : prodF n + 1 = x := by omega
    subst this; grind
```

`generalize … = x at *`：把所有 `2 ^ 2 ^ n` 換成新變數 `x`，之後就不用管它是怎麼來的。歸納假設 `ih` 變成 `prodF n + 2 = x + 1`，`omega` 推出 `prodF n + 1 = x`。`subst this` 把 `x` 全部替換成 `prodF n + 1`，目標變成 `p · (p + 2) + 2 = (p + 1)² + 1`（`p = prodF n`）——這是一個多項式恆等式，`grind` 搞定。

為什麼要繞這一圈而不是直接寫 `x − 1`？因為自然數的減法會「截斷」（`0 − 1 = 0`），代數運算容易出錯；把 `x` 換成 `p + 1` 就只剩加法和乘法，乾淨得多。

### 定理：`NumberTheory.fermat_coprime`

- **Lean 敘述**：

```lean
theorem fermat_coprime {m n : Nat} (h : m < n) : Nat.gcd (fermat m) (fermat n) = 1 := by
```

- **白話翻譯**：只要 `m < n`，`Fₘ` 和 `Fₙ` 的最大公因數就是 1。（`m > n` 的情形交換順序即可，`m = n` 當然不互質。）

- **證明思路**：見上面「數學背景」的三步：`d ∣ prodF n`、`d ∣ 2`、`Fₘ` 是奇數。

- **Lean 證明逐段解說**：

```lean
  have h1 : Nat.gcd (fermat m) (fermat n) ∣ prodF n :=
    Nat.dvd_trans (Nat.gcd_dvd_left _ _) (fermat_dvd_prodF n h)
```

第 1 步。`Nat.gcd_dvd_left`：gcd 整除左邊的數，即 `d ∣ Fₘ`。`fermat_dvd_prodF`（本章輔助引理）：`m < n` ⇒ `Fₘ ∣ prodF n`。`Nat.dvd_trans` 串起來（整除有遞移性）。

```lean
  have h2 : Nat.gcd (fermat m) (fermat n) ∣ 2 := by
    have := (Nat.dvd_add_right h1).mp (by rw [prodF_add_two]; exact Nat.gcd_dvd_right _ _)
    exact this
```

第 2 步。`Nat.dvd_add_right h1` 是 Lean core 的引理：若 `d ∣ a`，則 `d ∣ a + b ↔ d ∣ b`。這裡 `a = prodF n`、`b = 2`。用 `.mp`（取「⇒」方向），只要給出 `d ∣ prodF n + 2`；用 `prodF_add_two` 把它改寫成 `d ∣ Fₙ`，那正是 `Nat.gcd_dvd_right`。

```lean
  have hodd := fermat_odd m
  generalize hd : Nat.gcd (fermat m) (fermat n) = d at h2
  have hle := Nat.le_of_dvd (by decide) h2
  have hdm : d ∣ fermat m := hd ▸ Nat.gcd_dvd_left _ _
```

第 3 步的準備。`hodd`：`Fₘ % 2 = 1`（奇數）。`generalize` 把 gcd 取名為 `d`（同時保留 `hd : gcd … = d`），目標也變成 `d = 1`。`Nat.le_of_dvd`：若 `0 < 2` 且 `d ∣ 2`，則 `d ≤ 2`（`0 < 2` 用 `decide` 直接算）。`hdm`：`d ∣ Fₘ`，用 `hd ▸` 把 `Nat.gcd_dvd_left` 裡的 gcd 換成 `d`。

```lean
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with e | e | e
  · subst e; have := Nat.eq_zero_of_zero_dvd h2; omega
  · exact e
  · subst e; omega
```

`d ≤ 2` ⇒ `d` 只能是 0、1、2，用 `rcases` 分三種情況：

- `d = 0`：`0 ∣ 2` 表示 `2 = 0`（`Nat.eq_zero_of_zero_dvd`），荒謬，`omega` 收尾。
- `d = 1`：正是目標。
- `d = 2`：`2 ∣ Fₘ` 但 `Fₘ % 2 = 1`，`omega` 看得出矛盾（`omega` 懂「整除常數」與「模常數」）。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `fermat_dvd_prodF` | `m < n` ⇒ `Fₘ ∣ F₀F₁⋯Fₙ₋₁` | 對 `n` 遞迴：`m < n` 時由前一項傳遞，`m = n` 時 `Fₙ` 就是最後一個因子 |
| `fermat_odd` | `Fₘ` 是奇數（`Fₘ % 2 = 1`） | 寫 `2^m = k + 1`，則 `2^(2^m) = 2^k · 2` 是偶數，加 1 為奇數，`omega` |

## 本章值得注意的 Lean 寫法

- **`unfold fermat at *`**：展開定義；`at *` 表示在目標和所有假設一起展開。
- **`generalize 2 ^ 2 ^ n = x at *`**：把一個複雜的子式換成新變數，`at *` 同時作用在假設上（所以歸納假設 `ih` 也一起換）。`generalize hd : … = d at h2` 則額外記下等式 `hd`。
- **`subst this`**：有等式 `this : prodF n + 1 = x`（一邊是變數 `x`）時，把 `x` 全部替換掉並消去這個變數。
- **模式匹配式歸納**：`fermat_dvd_prodF` 用 `| 0, h => … | n + 1, h => …` 直接對 `n` 分情況，在第二支裡呼叫 `fermat_dvd_prodF n h'` 當作歸納假設。
- **`rcases … with h' | h'`**：把「或」的證明拆成兩個分支；`rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with e | e | e` 先就地證明一個三選一命題，再拆成三支。
- **`hd ▸ Nat.gcd_dvd_left _ _`**：`▸`（三角形，讀作 "rewrite by"）用等式 `hd` 改寫一個證明的型別：把 `gcd … ∣ fermat m` 改成 `d ∣ fermat m`。
- **`(Nat.dvd_add_right h1).mp`**：對一個 `↔` 定理取 `.mp`（modus ponens，「左推右」）或 `.mpr`（「右推左」）。
- **`absurd h (by omega)`**：`h : m < 0` 與「`m < 0` 不可能」放在一起，推出任何東西。
- **`omega` 處理整除與餘數**：`omega` 不只會解線性等式／不等式，也懂 `x % 2`、`2 ∣ x` 這種對**常數**取餘數或整除的條件。

## 小結

本章用 `F₀F₁⋯Fₙ₋₁ + 2 = Fₙ` 這條乘積恆等式，配合「公因數整除差值」與「Fermat 數是奇數」，證明 Fermat 數兩兩互質。整個證明只動用 Lean core 的自然數工具（`Nat.gcd`、`∣`、`omega`），是本庫數論部分短小但完整的範例。

目前沒有其他模組 `import Minilib.FermatNumbers`。
