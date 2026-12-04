# 第 15 章　Sqrt：平方根、Cauchy–Schwarz 與 √p 的無理性

> 原始檔：`Minilib/Sqrt.lean`（約 218 行）　依賴：`RealAnalysis`（第 14 章）、`NumberTheory`（第 7 章）　新增公理：無

## 本章重點

這一章定義實數的**平方根** `sqrt`，並證明它的基本性質：`√a · √a = a`、唯一性、`√(ab) = √a·√b`、保序等。存在性不用重新做上確界論證，而是直接**套用第 14 章的中間值定理**到 `x ↦ x²` 上——這是「大定理開始回本」的第一個例子。

有了平方根之後，本章接著證明幾個經典結果：二維 **Cauchy–Schwarz 不等式**與 **Minkowski（三角）不等式**（後者之後變成複數絕對值與平面距離的三角不等式）、**二次方程求根公式**、**對每個質數 `p`，√p 是無理數**、**算幾不等式** `2√(ab) ≤ a + b`。

招牌定理：`exists_sqrt`（平方根存在）、`sqrt_add_le`（Minkowski 不等式）、`sqrt_prime_irrational`（√p 無理）。

## 數學背景

### 平方根的存在：中間值定理的應用

要找 `r ≥ 0` 使 `r² = a`（`a ≥ 0`）。考慮函數 `f(x) = x²` 在區間 `[0, a + 1]` 上：
- `f(0) = 0 ≤ a`；
- `f(a + 1) = (a + 1)² ≥ a + 1 ≥ a`（因為 `a + 1 ≥ 1`，乘自己只會更大）。

`f` 連續，所以由中間值定理，`[0, a + 1]` 中有 `r` 使 `r² = a`。為什麼右端點取 `a + 1` 而不是 `a`？因為當 `0 < a < 1` 時 `a² < a`，取 `a` 會不夠大。

### 唯一性與「用平方比大小」

非負數的平方根只有一個：若 `x, y ≥ 0` 且 `x² = y²`，則 `x = y`。更一般地，`y ≥ 0` 且 `x² ≤ y²` 就推得 `x ≤ y`（若 `x > y ≥ 0`，則 `x² > y²`）。

這給了一個證明含根號等式／不等式的**標準套路**：
- 要證 `√a = r`：只要證 `r ≥ 0` 且 `r² = a`。
- 要證 `X ≤ Y`（`Y ≥ 0`）：只要證 `X² ≤ Y²`。

本章幾乎所有關於 `sqrt` 的定理都是這樣證的。

### Cauchy–Schwarz 與 Minkowski

**Lagrange 恆等式**（可以直接展開驗證）：

```
(a² + b²)(c² + d²) = (ac + bd)² + (ad − bc)²
```

右邊第二項 `≥ 0`，所以 `(ac + bd)² ≤ (a² + b²)(c² + d²)`，開根號就是 **Cauchy–Schwarz 不等式**：`ac + bd ≤ √(a² + b²)·√(c² + d²)`。用向量的話說：兩向量內積 ≤ 兩長度的乘積。

**Minkowski 不等式**：`|u + v| ≤ |u| + |v|`，其中 `u = (a, b)`、`v = (c, d)`，`|·|` 是向量長度。兩邊平方後，左邊 = `|u|² + |v|² + 2(ac + bd)`，右邊 = `|u|² + |v|² + 2|u||v|`，差別只在交叉項，正好用 Cauchy–Schwarz。這就是「三角形兩邊之和大於第三邊」。

### √p 是無理數

若 √p = x/y（`x, y` 是自然數，`y ≠ 0`），兩邊平方得 `x² = p·y²`。第 7 章（`NumberTheory`）的 `no_sqrt_prime` 已經證明：對質數 `p`，自然數方程 `x² = p·y²`（`y ≠ 0`）沒有解（用無窮遞降：`p | x²` ⇒ `p | x` ⇒ … 可以一直變小）。本章的工作只是把「實數上的等式」搬回「自然數上的等式」。

## 定義與符號

本章只有一個新定義：

```lean
/-- 平方根（`a < 0` 時為 `0`）。 -/
noncomputable def sqrt (a : Real) : Real :=
  if h : 0 ≤ a then Classical.choose (exists_sqrt h) else 0
```

- `if h : 0 ≤ a then … else …`：這是「**依賴型 if**」（dependent if），在 then 分支裡可以使用證明 `h : 0 ≤ a`。
- `Classical.choose (exists_sqrt h)`：`exists_sqrt h` 是一個存在性證明「`∃ r, 0 ≤ r ∧ r * r = a`」，`Classical.choose` 從中「挑出」一個 `r`。它依賴選擇公理（Lean 內建的 `Classical.choice`），所以無法真的計算，因此標記 `noncomputable`。配套的 `Classical.choose_spec` 保證挑出來的 `r` 確實滿足那個性質。
- `a < 0` 時隨便定成 `0`（數學上沒定義，但 Lean 的函數必須對所有輸入都有值）。這種「垃圾值」慣例在形式化數學裡很常見，相關定理都會加上 `0 ≤ a` 的前提。

**怎麼用 `sqrt`**：幾乎不需要展開定義，只要記住三件事：
1. `sqrt_nonneg a : 0 ≤ sqrt a`；
2. `mul_self_sqrt (ha : 0 ≤ a) : sqrt a * sqrt a = a`；
3. `sqrt_eq_of (hr : 0 ≤ r) (h : r * r = a) : sqrt a = r`（唯一性）。

```lean
theorem sqrt_eq_of {a r : Real} (hr : 0 ≤ r) (h : r * r = a) : sqrt a = r := by
  have ha : 0 ≤ a := by rw [← h]; exact sq_nonneg r
  exact eq_of_mul_self_eq (sqrt_nonneg a) hr (by rw [mul_self_sqrt ha, h])
```
先由 `a = r² ≥ 0` 得 `ha`；再用 `eq_of_mul_self_eq`（兩個非負數平方相等則相等）比較 `√a` 和 `r`：兩者平方都等於 `a`。之後 `sqrt_mul_self`、`sqrt_zero`、`sqrt_one`、`sqrt_mul`、`sqrt_mul_self_eq_abs` 全都是「給出一個候選答案 `r`，驗證 `r ≥ 0` 且 `r² = a`」。

另外本章開頭在泛型有序域 `F` 上（命名空間 `LinearOrderedField`）準備了幾個「用平方比大小」的工具：

```lean
theorem le_of_mul_self_le {x y : F} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  refine le_of_not_lt fun hyx => ?_
  have := mul_le_mul_left (le_of_lt hyx) y hy
  have := mul_lt_mul_right hyx (lt_of_le_of_lt hy hyx)
  grind
```
反證：若 `y < x`，則 `y·y ≤ y·x < x·x`，與 `x² ≤ y²` 矛盾。

## 招牌定理精講

### 定理：`Real.exists_sqrt`（平方根存在）

- **Lean 敘述**：

```lean
theorem exists_sqrt {a : Real} (ha : 0 ≤ a) : ∃ r, 0 ≤ r ∧ r * r = a := by
```

- **白話翻譯**：對每個非負實數 `a`，存在非負實數 `r` 使 `r · r = a`。

- **證明思路**：對 `f(x) = x·x` 在 `[0, a + 1]` 上用中間值定理，`c = a`：
  1. `0 ≤ a + 1`（區間非空）；
  2. `a ≤ (a + 1)²`（右端點夠大）；
  3. `f` 連續（兩個恆等函數相乘）；
  4. `f(0) = 0 ≤ a`。

- **Lean 證明逐段解說**：

```lean
  have hb : (0 : Real) ≤ a + 1 := by grind
  have hfb : a ≤ (a + 1) * (a + 1) := by
    have := mul_le_mul_left (show (1 : Real) ≤ a + 1 by grind) (a + 1) hb; grind
```
- `hb`：由 `ha` 線性推出，`grind` 直接搞定。`(0 : Real)` 是型別標註，告訴 Lean 這個 `0` 是實數。
- `hfb`：`mul_le_mul_left` 說「`1 ≤ a + 1` 兩邊同乘非負數 `a + 1`」，得到 `(a+1)·1 ≤ (a+1)·(a+1)`；再加上 `a ≤ a + 1`，`grind` 串起來。因為 `grind` 只會做**線性**不等式，像 `(a+1)²` 這種乘積要先用 `mul_le_mul_left` 手動產生，再交給 `grind`。（步驟 1、2）

```lean
  obtain ⟨r, hr0, _, hr⟩ := IVT (f := fun x => x * x) hb
    (fun x _ _ => continuousAt_mul (continuousAt_id x) (continuousAt_id x))
    (show (0 : Real) * 0 ≤ a by grind) hfb
  exact ⟨r, hr0, hr⟩
```
呼叫第 14 章的 `IVT`，用具名參數 `(f := fun x => x * x)` 指定函數（區間端點 `0`、`a + 1` 與目標值 `a` 會由 `hb`、`hfb` 推斷出來）：
- 連續性：第 13 章 `continuousAt_mul` 套在兩個 `continuousAt_id` 上（步驟 3）。
- `f(0) ≤ a`：寫成 `0 * 0 ≤ a`（步驟 4）。
- IVT 回傳 `∃ x, 0 ≤ x ∧ x ≤ a + 1 ∧ x * x = a`，`obtain` 拆開；中間的 `x ≤ a + 1` 用不到，寫 `_` 丟掉。

### 定理：`Real.sqrt_add_le`（Minkowski 不等式）

- **Lean 敘述**：

```lean
theorem sqrt_add_le (a b c d : Real) :
    sqrt ((a + c) * (a + c) + (b + d) * (b + d))
      ≤ sqrt (a * a + b * b) + sqrt (c * c + d * d) := by
```

- **白話翻譯**：對任意實數 `a, b, c, d`，向量 `(a, b)` 與 `(c, d)` 的和的長度，不超過兩個向量長度的和：`|u + v| ≤ |u| + |v|`。

- **證明思路**：
  1. 右邊 `√A + √C ≥ 0`（`A = a² + b²`、`C = c² + d²`），所以只要證左右的**平方**滿足不等式（`le_of_mul_self_le`）。
  2. 左邊平方 = `(a+c)² + (b+d)² = A + C + 2(ac + bd)`。
  3. 右邊平方 = `A + C + 2√A√C`。
  4. 由 Cauchy–Schwarz，`ac + bd ≤ √A√C`，得證。

- **Lean 證明逐段解說**：

```lean
  have hA : 0 ≤ a * a + b * b := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hC : 0 ≤ c * c + d * d := add_nonneg (sq_nonneg c) (sq_nonneg d)
  have hS : 0 ≤ (a + c) * (a + c) + (b + d) * (b + d) :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
```
三個根號內的量都非負（平方和），之後才能用 `mul_self_sqrt`。`sq_nonneg x : 0 ≤ x * x`，`add_nonneg`：兩個非負數的和非負。

```lean
  refine le_of_mul_self_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ?_
```
套用「`Y ≥ 0` 且 `X² ≤ Y²` ⇒ `X ≤ Y`」，`Y = √A + √C` 非負，目標變成 `√S · √S ≤ (√A + √C)·(√A + √C)`。（步驟 1）

```lean
  have := cauchy_schwarz a b c d
  have := mul_self_sqrt hA
  have := mul_self_sqrt hC
  rw [mul_self_sqrt hS]; grind
```
準備 Cauchy–Schwarz（`ac + bd ≤ √A·√C`）以及 `√A·√A = A`、`√C·√C = C`；把左邊 `√S·√S` 改寫成 `S`。剩下的就是：展開 `S` 與 `(√A + √C)²`，代入上面的等式，比較交叉項——`grind` 把 `√A`、`√C` 當成兩個未知數，做環展開與線性推理即可完成。（步驟 2–4）

`cauchy_schwarz` 本身也是同一個套路：用 `le_of_mul_self_le` 把問題化成平方，再用 `mul_mul_self`（`(xy)² = x²y²`）與 `mul_self_sqrt` 改寫，最後交給泛型的 `cauchy_schwarz_sq`（由 Lagrange 恆等式得到）。

### 定理：`Real.sqrt_prime_irrational`（√p 是無理數）

- **Lean 敘述**：

```lean
theorem sqrt_prime_irrational {p : Nat} (hp : NumberTheory.Prime p) (x y : Nat) (hy : y ≠ 0) :
    natCast x * Field.inv (natCast y) ≠ sqrt (natCast p) := by
```

- **白話翻譯**：
  - `p` 是質數（`NumberTheory.Prime p`，第 7 章的定義）。
  - `x, y` 是任意自然數，`y ≠ 0`。`natCast` 是第 12 章「把自然數當成實數」的嵌入函數。
  - `natCast x * Field.inv (natCast y)` 就是實數 `x/y`。
  - 結論：`x/y ≠ √p`。因為每個正有理數都能寫成 `x/y`，這就是「√p 不是有理數」。

- **證明思路**：
  1. 假設 `x/y = √p`。
  2. 兩邊平方：`(x/y)² = p`。
  3. 乘上 `y²`：`x² = p·y²`（實數上）。
  4. `natCast` 是單射且保持乘法，所以自然數上也有 `x·x = p·y·y`。
  5. 與第 7 章 `no_sqrt_prime` 矛盾。

- **Lean 證明逐段解說**：

```lean
  intro h
  have hypos : (0 : Real) < natCast y := natCast_pos y (Nat.pos_of_ne_zero hy)
  have hw : Field.inv (natCast y) * natCast y = 1 := Field.inv_mul_cancel _ (Ne.symm hypos.right)
```
`≠` 的定義是「`= → False`」，所以 `intro h` 引入假設 `h : x/y = √p`，目標變成 `False`。（步驟 1）
接著準備 `y > 0`（實數上）與 `y⁻¹·y = 1`。`hypos.right` 是 `0 ≠ natCast y`（本庫的 `<` 是 `≤ ∧ ≠`），`Ne.symm` 把它翻成 `natCast y ≠ 0`。

```lean
  have hsq : natCast x * Field.inv (natCast y) * (natCast x * Field.inv (natCast y)) = natCast p := by
    rw [h]; exact mul_self_sqrt (natCast_nonneg p)
```
把 `x/y` 換成 `√p`，再用 `√p · √p = p`。（步驟 2）

```lean
  -- 兩邊乘 `y²`：`x² = p·y²`
  have hreal : natCast x * natCast x = natCast p * natCast y * natCast y := by grind
```
`grind` 不懂除法／倒數，但它把 `Field.inv (natCast y)` 當成一個普通的未知數，利用環境中的 `hsq` 與 `hw`（`y⁻¹·y = 1`）做代數推理，就能消掉倒數得到 `x² = p·y²`。（步驟 3）

```lean
  have hnat : x * x = p * y * y := by
    apply natCast_inj
    rw [natCast_mul, natCast_mul, natCast_mul]
    exact hreal
  exact NumberTheory.no_sqrt_prime hp x y hy hnat
```
- `apply natCast_inj`：要證自然數等式 `x*x = p*y*y`，改證它們的 `natCast` 相等（`natCast` 是單射）。
- `natCast_mul`：`natCast (m * n) = natCast m * natCast n`，連用三次把目標化成 `hreal`。（步驟 4）
- 最後套第 7 章的 `no_sqrt_prime : x * x ≠ p * y * y`。（步驟 5）

`sqrt_two_irrational` 就是取 `p = 2`（`NumberTheory.prime_two`）的特例。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `mul_self_le_mul_self` | `0 ≤ x ≤ y ⇒ x² ≤ y²`（任意有序域） | 兩次 `mul_le_mul` 串起來 |
| `le_of_mul_self_le` | `y ≥ 0`、`x² ≤ y² ⇒ x ≤ y` | 反證，`y < x ⇒ y² < x²` |
| `eq_of_mul_self_eq` | 兩非負數平方相等則相等 | 兩個方向各用一次 `le_of_mul_self_le` |
| `mul_mul_self` | `(xy)² = x²y²` | `grind` |
| `lagrange` | 二維 Lagrange 恆等式 `(a²+b²)(c²+d²) = (ac+bd)² + (ad−bc)²` | `grind` 展開 |
| `cauchy_schwarz_sq` | `(ac+bd)² ≤ (a²+b²)(c²+d²)`（任意有序域） | 用 Lagrange 恆等式，多出的平方項非負 |
| `sqrt_nonneg` | `√a ≥ 0` | 展開定義，`split` 分兩種情況，用 `Classical.choose_spec` |
| `mul_self_sqrt` | `a ≥ 0 ⇒ √a · √a = a` | 同上；`a < 0` 分支與前提矛盾（`absurd`） |
| `sqrt_eq_of` | 唯一性：`r ≥ 0`、`r² = a ⇒ √a = r` | `eq_of_mul_self_eq` |
| `sqrt_mul_self` | `x ≥ 0 ⇒ √(x²) = x` | `sqrt_eq_of hx rfl` |
| `sqrt_mul_self_eq_abs` | `√(x²) = |x|` | `sqrt_eq_of`，`|x|·|x| = |x·x| = x²` |
| `sqrt_zero`、`sqrt_one` | `√0 = 0`、`√1 = 1` | `sqrt_eq_of` |
| `sqrt_mul` | `√(ab) = √a·√b`（`a, b ≥ 0`） | `sqrt_eq_of`，候選答案 `√a·√b` |
| `sqrt_le_sqrt` | `0 ≤ a ≤ b ⇒ √a ≤ √b` | `le_of_mul_self_le` |
| `eq_zero_of_sqrt_eq_zero` | `√a = 0 ⇒ a = 0` | `a = √a·√a = 0·0` |
| `mul_self_sqrt_two` | `√2·√2 = 2` | `mul_self_sqrt` |
| `cauchy_schwarz` | `ac + bd ≤ √(a²+b²)·√(c²+d²)` | 平方後化為 `cauchy_schwarz_sq` |
| `complete_square` | 配方 `4a(ax²+bx+c) = (2ax+b)² − (b²−4ac)` | 第 3 章 `Field.complete_square` 取 `t = 2` |
| `quadratic_formula` | **求根公式**：`a ≠ 0`、`D = b² − 4ac ≥ 0` 時 `ax²+bx+c = 0 ⇔ x = (−b ± √D)/(2a)` | 第 3 章任意域版本 `Field.quadratic_eq_zero_iff` 取 `s = √D` |
| `sqrt_two_irrational` | √2 是無理數 | `sqrt_prime_irrational` 取 `p = 2` |
| `le_of_sub_nonneg` | `0 ≤ a − b ⇒ b ≤ a` | `grind` |
| `am_gm` | **算幾不等式** `2√(ab) ≤ a + b`（`a, b ≥ 0`） | `(√a − √b)² ≥ 0` 展開，配 `sqrt_mul` |

## 本章值得注意的 Lean 寫法

- **`if h : 0 ≤ a then … else …`（依賴型 if）**：跟普通 `if` 的差別在於 then 分支可以用證明 `h`。因為 `exists_sqrt` 需要 `0 ≤ a` 這個證明當參數，所以必須用這種寫法。要判斷 `0 ≤ a` 是否成立需要可判定性，由 `attribute [local instance] Classical.propDecidable` 提供（見第 13 章）。

- **`Classical.choose` / `Classical.choose_spec`**：從 `∃ x, P x` 的證明中取出一個具體的 `x`（`choose`），以及它滿足 `P` 的證明（`choose_spec`）。這是「用存在性定理來定義函數」的標準手法，代價是 `noncomputable`。

- **`unfold sqrt` + `split` + `next h => …`**：`unfold` 把 `sqrt` 換成它的定義；`split` 對目標裡的 `if` 分成兩個情況；`next h =>` 進入下一個目標並把該情況的假設命名為 `h`（`h : 0 ≤ a` 或 `h : ¬ 0 ≤ a`）。

- **`absurd ha h`**：`ha : P`、`h : ¬P` ⇒ 任何結論。

- **`(0 : Real)`、`(1 : Real)`**：型別標註。單獨寫 `0` 時 Lean 不知道是哪種 `0`（自然數？實數？），加上標註就清楚了。

- **`apply natCast_inj`**：`natCast_inj : natCast m = natCast n → m = n`。目標是 `m = n` 時 `apply` 它，目標就變成前提 `natCast m = natCast n`。這是「把問題搬到另一個世界去證」的常用技巧。

- **兩個命名空間**：本章前段在 `LinearOrderedField`（對任意有序域成立的工具），後段在 `Real`（需要完備性的平方根）。所以完整名稱是 `LinearOrderedField.le_of_mul_self_le`、`Real.sqrt`、`Real.exists_sqrt` 等。

- **`grind` 與非線性項**：`grind` 能做環恆等式展開，但不等式部分只做線性推理。所以像 `hfb`、`sqrt_add_le` 都是先手動產生「乘積形式」的不等式（`mul_le_mul_left`、`cauchy_schwarz`），把非線性項當成原子，再讓 `grind` 線性組合。

## 小結

本章把第 14 章的中間值定理變成一個實用的函數 `sqrt`，並示範了處理根號的標準套路：**唯一性 `sqrt_eq_of` 證等式、`le_of_mul_self_le` 證不等式**。Minkowski 不等式之後會變成第 62 章（`Complex`）複數絕對值的三角不等式與第 150 章（`Geometry`）平面距離的三角不等式。

直接依賴本章的模組有：第 16 章（`Binet`，用 √5）、第 54 章（`SqrtIrrational`）、第 62 章（`Complex`）、第 102 章（`VectorNorm`）、第 150 章（`Geometry`）、第 151 章（`PlaneCurve`）、第 193 章（`CLTPrep`）。
