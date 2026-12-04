# 第 69 章　AMGM：n 元算幾不等式

> 原始檔：`Minilib/AMGM.lean`（約 90 行）　依賴：`ExpIneq`（第 68 章）　新增公理：無

## 本章重點

這一章證明著名的**算幾不等式**（AM–GM inequality，算術平均 ≥ 幾何平均）的 `n` 元版本：若 `a₀, …, aₙ₋₁ ≥ 0`、`n ≥ 1`，則

```
a₀ a₁ ⋯ aₙ₋₁ ≤ ((a₀ + ⋯ + aₙ₋₁) / n)ⁿ
```

（招牌定理 `am_gm_n`）。證法是數學家 Pólya（波利亞）的經典巧思：只用上一章的 `1 + x ≤ eˣ`，對每一項各用一次、再全部相乘，就完成了。中間步驟 `prod_le_exp` 本身也是一個漂亮的不等式。本章還定義了有限乘積 `prodR`。下一章（第 70 章 `ExpGrowth`）會用到這裡的小引理 `npow_pos`。

## 數學背景

**算幾不等式**說：一群非負數的「平均值」（算術平均 `(a₀ + ⋯ + aₙ₋₁)/n`）至少和它們的「幾何平均」（`ⁿ√(a₀ ⋯ aₙ₋₁)`）一樣大。兩邊同時取 `n` 次方就是上面的形式，這樣可以避開開根號。

例子：`a = 1, 4`，算術平均 `2.5`，幾何平均 `√4 = 2`，確實 `4 = 1·4 ≤ 2.5² = 6.25`。

**Pólya 的證法**：

1. 任取一個正數 `A`。對每個 `aᵢ`，把 `1 + x ≤ eˣ` 用在 `x = aᵢ/A − 1`：
   ```
   aᵢ / A = 1 + (aᵢ/A − 1) ≤ exp(aᵢ/A − 1)
   ```
   兩邊乘 `A` 得 `aᵢ ≤ A · exp(aᵢ/A − 1)`。
2. 因為兩邊都非負，可以把 `n` 個不等式相乘：
   ```
   a₀ ⋯ aₙ₋₁ ≤ Aⁿ · exp(a₀/A − 1) ⋯ exp(aₙ₋₁/A − 1) = Aⁿ · exp(Σ (aᵢ/A − 1))
   ```
   （用了 `eˣ eʸ = e^{x+y}`）。這就是 `prod_le_exp`。
3. 現在**巧妙地選 `A` 為算術平均** `A = S/n`（`S = Σ aᵢ`）。則
   ```
   Σ (aᵢ/A − 1) = S/A − n = n − n = 0
   ```
   所以指數部分是 `e⁰ = 1`，得到 `Π aᵢ ≤ Aⁿ = (S/n)ⁿ`。

唯一的麻煩是第 3 步需要 `A > 0`，也就是 `S > 0`。若 `S = 0`，因為每項非負，所有項都是 0，乘積是 0，不等式顯然成立。

## 定義與符號

```lean
/-- 前 `n` 項的乘積 `a₀ ⋯ aₙ₋₁`。 -/
noncomputable def prodR (a : Nat → Real) : Nat → Real
  | 0 => 1
  | n + 1 => prodR a n * a n
```

- `a : Nat → Real`：一個實數數列，`a k` 就是第 `k` 項 `aₖ`。
- `prodR a n`：前 `n` 項的乘積。用**遞迴**（recursion）定義：空乘積是 1；前 `n+1` 項的乘積 = 前 `n` 項的乘積再乘上 `a n`。
- `noncomputable`：因為本庫的實數 `Real` 不是可以實際計算的資料結構，涉及它的定義要標上這個關鍵字（見第 1 章）。

沿用的符號：

- `partialSum a n`（第 18 章 `Series`）：前 `n` 項的和 `a₀ + ⋯ + aₙ₋₁`，同樣是遞迴定義（`partialSum u 0 = 0`、`partialSum u (n+1) = partialSum u n + u n`）。
- `npow A n`（第 3 章 `Algebra`）：`Aⁿ`，遞迴定義 `npow a 0 = 1`、`npow a (n+1) = npow a n * a`。
- `natCast n`：把自然數 `n` 轉成實數。
- `inv A`：`1/A`。

## 招牌定理精講

### 定理：`Minilib.Log.prod_le_exp`

- **Lean 敘述**：

```lean
theorem prod_le_exp {a : Nat → Real} (h : ∀ k, 0 ≤ a k) {A : Real} (hA : 0 < A) (n : Nat) :
    prodR a n ≤ npow A n * exp (partialSum (fun k => a k * inv A - 1) n) := by
```

- **白話翻譯**：`a` 是數列，`h` 說每項都非負；`A` 是正數。結論：對每個 `n`，`a₀ ⋯ aₙ₋₁ ≤ Aⁿ · exp(Σ_{k<n} (aₖ/A − 1))`。

- **證明思路**：對 `n` 做數學歸納法。`n = 0` 時兩邊都是 1。從 `n` 推到 `n+1`：左邊多乘一個 `aₙ`，右邊多乘一個 `A · exp(aₙ/A − 1)`；而 `aₙ ≤ A · exp(aₙ/A − 1)`（由 `1 + x ≤ eˣ`），兩個非負不等式相乘即可。

- **Lean 證明逐段解說**：

```lean
  induction n with
  | zero => show (1 : Real) ≤ 1 * exp 0; rw [exp_zero, one_mul]; exact le_refl 1
```

`induction n with` 開始歸納法。基底情況：`prodR a 0 = 1`、`npow A 0 = 1`、`partialSum _ 0 = 0`，這些都是定義上成立，所以可以用 `show` 直接把目標寫成 `1 ≤ 1 * exp 0`，再改寫 `exp 0 = 1`、`1 · 1 = 1`。

```lean
  | succ n ih =>
    show prodR a n * a n ≤ npow A n * A * exp (partialSum (fun k => a k * inv A - 1) n + (a n * inv A - 1))
    have hi : A * inv A = 1 := mul_inv_cancel A (fun e => hA.2 e.symm)
    have h1 := add_one_le_exp (a n * inv A - 1)
    have h2 := mul_le_mul_right h1 (le_of_lt hA)
    have e : (1 + (a n * inv A - 1)) * A = a n := by
      have : (1 + (a n * inv A - 1)) * A = a n * (A * inv A) := by grind
      rw [this, hi, mul_one]
    rw [e] at h2
```

歸納步驟。`ih` 是歸納假設（`n` 時成立）。第一行 `show` 把三個遞迴定義各展開一層。接著：
- `h1`：`1 + (aₙ/A − 1) ≤ exp(aₙ/A − 1)`（第 68 章的 `add_one_le_exp`）。
- `h2`：兩邊乘 `A`（`mul_le_mul_right`：`a ≤ b` 且 `c ≥ 0` ⇒ `a·c ≤ b·c`）。
- `e`：左邊化簡，`(1 + aₙ/A − 1)·A = aₙ·(A·A⁻¹) = aₙ`。這裡先用 `grind` 證明一個中間形式，再用 `hi` 改寫，是因為 `grind` 不太會處理「倒數乘自己等於 1」這種需要非零條件的事。
- 改寫後 `h2 : aₙ ≤ exp(aₙ/A − 1) · A`。

```lean
    rw [exp_add]
    have h3 := mul_le_mul_right ih (h n)
    have h4 := mul_le_mul_right h2 (le_of_lt (mul_pos (npow_pos hA n) (exp_pos (partialSum (fun k => a k * inv A - 1) n))))
    grind
```

`exp_add` 把 `exp(Σ + t)` 拆成 `exp Σ · exp t`。然後做「兩個不等式相乘」的標準兩步：
- `h3`：歸納假設兩邊乘 `aₙ ≥ 0`：`prodR a n · aₙ ≤ (Aⁿ · exp Σ) · aₙ`。
- `h4`：`h2` 兩邊乘 `Aⁿ · exp Σ > 0`：`aₙ · (Aⁿ exp Σ) ≤ exp(t) · A · (Aⁿ exp Σ)`。
- `grind` 把兩條串起來並整理乘法的順序。

### 定理：`Minilib.Log.am_gm_n`

- **Lean 敘述**：

```lean
theorem am_gm_n {a : Nat → Real} (h : ∀ k, 0 ≤ a k) {n : Nat} (hn : 0 < n) :
    prodR a n ≤ npow (partialSum a n * inv (natCast n)) n := by
```

- **白話翻譯**：`a` 是非負數列，`n ≥ 1`。結論：`a₀ ⋯ aₙ₋₁ ≤ ((a₀ + ⋯ + aₙ₋₁) · (1/n))ⁿ`，也就是幾何平均的 `n` 次方 ≤ 算術平均的 `n` 次方。

- **證明思路**：若總和 `S = 0`，最後一項必為 0，乘積為 0。否則令 `A = S/n > 0`，套 `prod_le_exp`，用 `partialSum_affine` 把指數部分化成 `S/A − n = 0`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hS := partialSum_nonneg h (m + 1)
  have hN : 0 < natCast (m + 1) := natCast_pos _ hn
  have hiN : natCast (m + 1) * inv (natCast (m + 1)) = 1 := mul_inv_cancel _ (fun e => hN.2 e.symm)
```

因為 `n ≥ 1`，把 `n` 寫成 `m + 1`（`omega` 證明 `n = (n − 1) + 1`）。`obtain ⟨m, rfl⟩` 的 `rfl` 會把所有的 `n` 直接替換成 `m + 1`。這樣做的好處是 `prodR a (m+1)` 可以展開一層。接著準備：和非負 `hS`、`n > 0`（實數版）`hN`、`n · (1/n) = 1` 的 `hiN`。

```lean
  by_cases h0 : partialSum a (m + 1) = 0
  · -- 和為 0：最後一項為 0，乘積為 0
    have hl : a m ≤ partialSum a (m + 1) := by
      show a m ≤ partialSum a m + a m; have := partialSum_nonneg h m; grind
    have : a m = 0 := by have := h m; grind
    show prodR a m * a m ≤ _
    rw [this, mul_zero]; exact npow_nonneg (by rw [h0, zero_mul]; exact le_refl 0) _
```

情況一：和為 0。最後一項 `aₘ ≤ 總和 = 0`，又 `aₘ ≥ 0`，所以 `aₘ = 0`。左邊 `prodR a m · aₘ = 0`，右邊 `(0 · (1/n))ⁿ = 0ⁿ ≥ 0`（`npow_nonneg`），成立。

```lean
  · have hpos : 0 < partialSum a (m + 1) := ⟨hS, fun e => h0 e.symm⟩
    obtain ⟨A, hA⟩ : ∃ A, A = partialSum a (m + 1) * inv (natCast (m + 1)) := ⟨_, rfl⟩
    have hApos : 0 < A := by rw [hA]; exact mul_pos hpos (inv_pos hN)
    have hiA : A * inv A = 1 := mul_inv_cancel A (fun e => hApos.2 e.symm)
    have key := prod_le_exp h hApos (m + 1)
    rw [partialSum_affine] at key
```

情況二：和為正。用 `obtain ⟨A, hA⟩ : ∃ A, A = … := ⟨_, rfl⟩` 這個小技巧把算術平均取名為 `A`，證明 `A > 0`，再套用 `prod_le_exp` 得到 `key`。`partialSum_affine` 把 `Σ (aₖ · (1/A) − 1)` 改寫成 `S · (1/A) − n`。

```lean
    have e : partialSum a (m + 1) * inv A = natCast (m + 1) := by
      have hS' : partialSum a (m + 1) = A * natCast (m + 1) := by
        rw [hA, mul_assoc, CommRing.mul_comm (inv _), hiN, mul_one]
      rw [hS']; grind
    rw [e, show natCast (m + 1) - natCast (m + 1) = (0 : Real) by grind, exp_zero, mul_one] at key
    rw [← hA]; exact key
```

計算 `S/A = n`：先由 `A = S/n` 得 `S = A·n`（`hS'`，用結合律、交換律與 `hiN`），再 `S/A = A·n/A = n`（`grind` 會用到 `hiA`）。把 `key` 裡的指數改寫成 `n − n = 0`、`exp 0 = 1`、`Aⁿ · 1 = Aⁿ`，得到 `prodR a n ≤ Aⁿ`。最後把目標裡的算術平均換回 `A`（`rw [← hA]`），就和 `key` 一模一樣。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `prodR`（def） | 前 `n` 項乘積 | 遞迴定義 |
| `prodR_nonneg` | 每項非負 ⇒ 乘積非負 | 對 `n` 歸納，`mul_nonneg` |
| `npow_pos` | `t > 0` ⇒ `tⁿ > 0` | 對 `n` 歸納，`mul_pos` |
| `partialSum_affine` | `Σ_{k<n} (aₖ c − 1) = (Σ aₖ) c − n` | 對 `n` 歸納，每步展開定義後 `grind` |

## 本章值得注意的 Lean 寫法

- **`induction n with | zero => … | succ n ih => …`**：數學歸納法。`zero` 是基底，`succ n ih` 是歸納步驟，`ih` 是歸納假設。
- **`show` 展開遞迴定義**：`prodR a (n+1)` 和 `prodR a n * a n` 是定義上相等，用 `show` 直接把目標寫成展開後的樣子，Lean 會檢查它們確實相同。
- **`obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩`**：把 `n` 改寫成 `m + 1` 的形式；`rfl` 模式會直接用等式取代變數。
- **`obtain ⟨A, hA⟩ : ∃ A, A = … := ⟨_, rfl⟩`**：替長式子取名字，之後用 `rw [hA]`／`rw [← hA]` 在名字與式子之間切換。
- **`hA.2`**：`0 < A` 在本庫是 `0 ≤ A ∧ 0 ≠ A`，`.2` 取出 `0 ≠ A`，搭配 `fun e => hA.2 e.symm` 做出 `A ≠ 0`。
- **「兩個不等式相乘」的模式**：`mul_le_mul_right` 兩次，再交給 `grind` 串接，本庫中很常見。

## 小結

本章用 Pólya 的證法，把 `1 + x ≤ eˣ` 變成了 `n` 元算幾不等式：關鍵是 `prod_le_exp` 對任意 `A > 0` 都成立，再挑 `A` 為算術平均讓指數部分消失。直接 `import Minilib.AMGM` 的模組是第 70 章（`ExpGrowth`），它借用本章的小引理 `npow_pos`（正數的冪為正）來證明「指數成長勝過多項式」；`am_gm_n` 本身則是一個獨立的成果，庫中其他模組目前沒有直接引用它（第 183 章 `WeightedAMGM` 另外從第 68 章出發證明加權版本）。
