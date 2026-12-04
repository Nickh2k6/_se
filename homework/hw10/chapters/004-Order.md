# 第 4 章　Order：線性有序域與不等式工具箱

> 原始檔：`Minilib/Order.lean`（約 789 行）　依賴：`Algebra`（第 3 章）　新增公理：無（類別欄位就是序公理；部分證明沿用第 2 章的 `em`）

## 本章重點

- 本章定義**線性有序域**（linear ordered field，一個「可以比大小」的域，例如有理數 ℚ、實數 ℝ）的型別類別 `LinearOrderedField`：它是第 3 章的 `Field` 再加上一個 `≤`，以及 7 條序公理。
- 從這 7 條公理出發，本章推出一整套**不等式工具箱**：加法與乘法保序、正負號規則（負負得正）、平方非負 `sq_nonneg`、倒數保號與反序 `inv_pos`／`inv_le_inv`、絕對值 `abs`、`min`／`max`、「一半」`half`，以及**三角不等式** `abs_triangle` 和反向三角不等式 `abs_abs_sub_le`。
- 整章的樞紐是 `abs_le`：`|x| ≤ y ⇔ -y ≤ x ≤ y`，它把「絕對值」問題化成兩個普通不等式。
- 這一層是**泛型**的：所有定理對任何有序域都成立。第 5 章（`Grind`）會把本章的類別接上 Lean 的自動化 tactic `grind`；之後的極限（第 13 章 `Limits`）、實數（第 12 章 `Real`）、微積分全都建立在本章之上。微積分裡常見的 ε-δ 論證所需的 `abs`、`min`、`half` 也都在這裡準備好。

## 數學背景

### 什麼是「有序域」？

域（第 3 章）只有加減乘除。有序域再加上「比大小」，而且要求大小關係和運算**相容**。本章採用的公理是：

1. **全序**（total order，任兩個元素都能比較）：
   - 自反：`a ≤ a`
   - 遞移：`a ≤ b`、`b ≤ c` ⇒ `a ≤ c`
   - 反對稱：`a ≤ b`、`b ≤ a` ⇒ `a = b`
   - 完全性：`a ≤ b` 或 `b ≤ a`
2. **與加法相容**：`a ≤ b` ⇒ `c + a ≤ c + b`（兩邊加同一個數，不等號不變）。
3. **與乘法相容**：`a ≤ b` 且 `0 ≤ c` ⇒ `c·a ≤ c·b`（兩邊乘同一個**非負**數，不等號不變）。
4. `0 ≤ 1`。

就這樣。高中學的「負負得正」、「平方非負」、「`0 < a ≤ b` 則 `1/b ≤ 1/a`」等，全都是從這幾條推出來的**定理**。

小例子：為什麼 `0 ≤ a²`？
- 若 `0 ≤ a`，用公理 3（`c = a`）：`a·0 ≤ a·a`，即 `0 ≤ a²`。
- 若 `a ≤ 0`，則 `0 ≤ -a`，再用公理 3：`(-a)·0 ≤ (-a)(-a) = a²`。

### 絕對值與三角不等式

絕對值定義為 `|x| = x`（若 `0 ≤ x`）、否則 `-x`。微積分的 ε-δ 定義（例如「`|f(x) − L| < ε`」）全靠它。最重要的性質是**三角不等式** `|a + b| ≤ |a| + |b|`：兩個量相加，「大小」不會超過各自大小的和。

證明三角不等式的標準技巧是先證：

> `|x| ≤ y` ⇔ `-y ≤ x ≤ y`

這樣 `|a + b| ≤ |a| + |b|` 就變成兩個普通不等式：`-(|a| + |b|) ≤ a + b` 和 `a + b ≤ |a| + |b|`，而它們只要把 `-|a| ≤ a ≤ |a|` 和 `-|b| ≤ b ≤ |b|` 相加即可。

### 為什麼要 `half`？

ε-δ 證明常寫「取 ε/2」。但在抽象的有序域裡沒有字面值 `2`（第 3 章提過），所以本章定義 `half ε = ε * inv (1 + 1)`，並證明 `half ε + half ε = ε`、`0 < half ε`。有序域裡 `1 + 1 > 0`，所以 `1 + 1 ≠ 0`，除以它是合法的。

## 定義與符號

### 型別類別 `LinearOrderedField`

```lean
/-- 線性有序域：域加上線性序與兩條相容性公理。 -/
class LinearOrderedField (F : Type) extends Field F, LE F where
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : F}, a ≤ b → ∀ c : F, c + a ≤ c + b
  mul_le_mul_left : ∀ {a b : F}, a ≤ b → ∀ c : F, 0 ≤ c → c * a ≤ c * b
  zero_le_one : (0 : F) ≤ 1
```

逐欄說明：

- `extends Field F, LE F`：同時繼承第 3 章的 `Field`（於是有 `+ - * inv`、`0`、`1` 以及所有域公理）和 Lean core 的 `LE`（提供 `≤` 符號；`LE` 只有一個欄位 `le : F → F → Prop`）。這就是 class 繼承的威力：寫 `[LinearOrderedField F]` 就自動也是 `Field`、`CommRing`、`Ring`，第 3 章的定理全部可以直接用。
- `le_refl`、`le_trans`、`le_antisymm`、`le_total`：全序的四條公理。注意 `le_trans` 的三個元素是**明確參數**，所以使用時常寫成 `le_trans _ _ _ h1 h2`（三個 `_` 讓 Lean 自己推斷）。
- `add_le_add_left : ∀ {a b : F}, a ≤ b → ∀ c : F, c + a ≤ c + b`：加法相容。`{a b : F}` 是隱式的（從 `a ≤ b` 的證明推斷），`c` 是明確的。用法：`add_le_add_left h c`。
- `mul_le_mul_left : ∀ {a b : F}, a ≤ b → ∀ c : F, 0 ≤ c → c * a ≤ c * b`：乘法相容，需要 `0 ≤ c`。用法：`mul_le_mul_left h c hc`。
- `zero_le_one : (0 : F) ≤ 1`：`(0 : F)` 標明 `0` 是 F 型別的（否則 Lean 會當成自然數）。

注意：**嚴格小於 `<` 不是公理欄位**，而是用定義加進來的。

### 嚴格序 `<`

```lean
/-- 嚴格序。 -/
instance : LT F := ⟨fun a b => a ≤ b ∧ a ≠ b⟩
```

- `LT` 是 Lean core 的「小於」類別。這行說：在有序域裡，`a < b` **按定義就是** `a ≤ b ∧ a ≠ b`。
- 因此，若 `h : a < b`，則 `h.left : a ≤ b`、`h.right : a ≠ b`；要證明 `a < b`，就造一對 `⟨a ≤ b 的證明, a ≠ b 的證明⟩`。本章到處都是 `refine ⟨…, ?_⟩` 然後 `intro heq` 去證「不相等」的寫法，就是這個緣故。

### 古典可判定性

```lean
attribute [local instance] Classical.propDecidable
```

接下來的 `abs`、`min`、`max` 都用 `if … then … else …` 定義。Lean 的 `if c then …` 要求條件 `c` 是**可判定的**（`Decidable c`，也就是有演算法能算出它是真是假）。但抽象有序域上的 `0 ≤ x` 沒有演算法可以判定。`Classical.propDecidable` 是 Lean core 提供的「用經典邏輯宣稱每個命題都可判定」的實例；`attribute [local instance]` 讓它只在本段生效。代價是：這些定義不能真的被執行，所以要加 `noncomputable`。

### 絕對值、最小值、最大值、一半

```lean
/-- 絕對值（以 `ite` 定義，非可計算）。 -/
noncomputable def abs (x : F) : F := if 0 ≤ x then x else -x

/-- 兩數的較小者。 -/
noncomputable def min (a b : F) : F := if a ≤ b then a else b

/-- 兩數的較大者。 -/
noncomputable def max (a b : F) : F := if a ≤ b then b else a

/-- 一半（`ε * inv (1+1)`，避免字面值 `2`）。 -/
noncomputable def half (ε : F) : F := ε * inv (1 + 1)
```

- `noncomputable def`：告訴 Lean「這個定義不需要能編譯成可執行的程式」（因為用到古典的可判定性）。
- `if c then x else y` 在 Lean 內部叫 `ite c x y`（if-then-else 的縮寫）。要「打開」它，本章使用 Lean core 的兩條引理：`ite_eq_left : c → ite c t e = t` 與 `ite_eq_right : ¬c → ite c t e = e`。標準用法是：

```lean
theorem abs_of_nonneg {x : F} (h : 0 ≤ x) : abs x = x := by
  show (if 0 ≤ x then x else -x) = x
  rw [ite_eq_left h]
```

  先用 `show` 把 `abs x` 換成它的定義，再用 `ite_eq_left h` 改寫。之後的證明幾乎都不直接碰 `if`，而是透過 `abs_of_nonneg`、`abs_of_nonpos` 這兩條「說明書」。

## 招牌定理精講

### 定理：`Minilib.LinearOrderedField.sq_nonneg`

- **Lean 敘述**：

```lean
theorem sq_nonneg (a : F) : 0 ≤ a * a := by
```

- **白話翻譯**：
  - 背景：`F` 是任意一個線性有序域。
  - `(a : F)`：任意元素。
  - 結論：`0 ≤ a·a`。
  - 一句話：**任何數的平方都非負。** 這是後面無數不等式（例如 AM-GM、Cauchy–Schwarz）的起點，也常以 `grind [sq_nonneg (a - b)]` 的形式當提示交給 `grind`。

- **證明思路**：用 `le_total` 分成 `0 ≤ a` 與 `a ≤ 0` 兩種情況（見「數學背景」的小例子）。
  1. `0 ≤ a`：把乘法相容公理用在 `0 ≤ a` 上、乘數取 `a`，得 `a·0 ≤ a·a`。
  2. `a ≤ 0`：先得到 `0 ≤ -a`，再對 `0 ≤ -a` 乘上 `-a`，得 `(-a)·0 ≤ (-a)(-a)`，而 `(-a)(-a) = a·a`。

- **Lean 證明逐段解說**：

```lean
  cases le_total 0 a with
  | inl h =>
    have h1 := mul_le_mul_left h a h
    rw [mul_zero] at h1
    exact h1
```

  - `cases le_total 0 a with`：對全序公理 `0 ≤ a ∨ a ≤ 0` 分情況。
  - 情況一 `h : 0 ≤ a`：`mul_le_mul_left h a h` 的意思是「把 `0 ≤ a` 兩邊左乘 `a`（而 `a` 非負，證據仍是 `h`）」，得 `h1 : a * 0 ≤ a * a`。`rw [mul_zero] at h1` 用第 3 章的 `mul_zero` 把左邊化成 `0`。

```lean
  | inr h =>
    have hn : 0 ≤ -a := neg_nonneg h
    have heq : a * a = -a * -a := by rw [neg_mul, mul_neg, neg_neg]
    have h2 := mul_le_mul_left hn (-a) hn
    rw [mul_zero, ← heq] at h2
    exact h2
```

  - 情況二 `h : a ≤ 0`：`neg_nonneg`（本章較早證的引理：`a ≤ 0 ⇒ 0 ≤ -a`）得 `hn`。
  - `heq`：負負得正 `a·a = (-a)(-a)`，用第 3 章的 `neg_mul`、`mul_neg`、`neg_neg` 改寫：`-a * -a` → `-(a * -a)` → `-(-(a*a))` → `a * a`。
  - `h2 : -a * 0 ≤ -a * -a`；`rw [mul_zero, ← heq] at h2` 化成 `0 ≤ a * a`。

### 定理：`Minilib.LinearOrderedField.abs_le`

- **Lean 敘述**：

```lean
/-- **樞紐引理**：`|x| ≤ y ↔ -y ≤ x ∧ x ≤ y`。 -/
theorem abs_le {x y : F} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
```

- **白話翻譯**：
  - `{x y : F}`：任意兩個元素。
  - 結論：`|x| ≤ y` 若且唯若 `-y ≤ x` 且 `x ≤ y`。
  - 一句話：**「x 的大小不超過 y」等同於「x 夾在 -y 和 y 之間」。** 這是把絕對值不等式化成普通不等式的萬用轉換器。

- **證明思路**：先準備兩條小引理：`le_abs_self : x ≤ |x|` 與 `neg_le_abs_self : -x ≤ |x|`（各自分 `x` 正負兩種情況證明）。
  - （⇒）`x ≤ |x| ≤ y` 得 `x ≤ y`。另外，由 `-x ≤ |x|` 取負號得 `-|x| ≤ x`；由 `|x| ≤ y` 取負號得 `-y ≤ -|x|`；串起來 `-y ≤ x`。
  - （⇐）分情況：若 `0 ≤ x`，`|x| = x ≤ y`；若 `x ≤ 0`，`|x| = -x`，而由 `-y ≤ x` 取負號得 `-x ≤ y`。
  - 「取負號會反轉不等號」用的是 `neg_le_neg : a ≤ b ⇒ -b ≤ -a`。

- **Lean 證明逐段解說**：

```lean
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 : -y ≤ -(abs x) := neg_le_neg h
      have h2 : -(abs x) ≤ x := by
        have hh := neg_le_neg (neg_le_abs_self x)
        rwa [Ring.neg_neg] at hh
      exact le_trans _ _ _ h1 h2
    · exact le_trans _ _ _ (le_abs_self x) h
```

  - `constructor`：把 `↔` 拆成兩個方向。
  - ⇒ 方向：`refine ⟨?_, ?_⟩` 把目標的 `∧` 拆成兩個洞。
    - 第一個洞 `-y ≤ x`：`h1` 是 `-y ≤ -|x|`；`h2` 先得到 `-|x| ≤ -(-x)`，再用 `rwa [Ring.neg_neg] at hh`（`rwa` = `rw` 之後馬上 `assumption`，即「改寫完就用假設結束」）化成 `-|x| ≤ x`。`le_trans` 串起來。
    - 第二個洞 `x ≤ y`：`le_trans` 串起 `x ≤ |x|` 和 `|x| ≤ y`。

```lean
  · intro h
    cases le_total 0 x with
    | inl hpos => rw [abs_of_nonneg hpos]; exact h.right
    | inr hx0 =>
      rw [abs_of_nonpos hx0]
      have hh := neg_le_neg h.left
      rwa [Ring.neg_neg] at hh
```

  - ⇐ 方向：`h : -y ≤ x ∧ x ≤ y`。
    - `0 ≤ x`：`abs_of_nonneg` 把 `|x|` 換成 `x`，目標 `x ≤ y` 就是 `h.right`。（`;` 讓兩個 tactic 寫在同一行。）
    - `x ≤ 0`：`|x|` 換成 `-x`，目標 `-x ≤ y`。`neg_le_neg h.left : -x ≤ -(-y)`，再用 `neg_neg` 化簡。

### 定理：`Minilib.LinearOrderedField.abs_triangle`

- **Lean 敘述**：

```lean
/-- 三角不等式。 -/
theorem abs_triangle (a b : F) : abs (a + b) ≤ abs a + abs b := by
```

- **白話翻譯**：
  - `(a b : F)`：任意兩個元素。
  - 結論：`|a + b| ≤ |a| + |b|`。
  - 一句話：**和的絕對值不超過絕對值的和。** 它是極限、連續、收斂等所有 ε-δ 證明的主力工具。

- **證明思路**：用 `abs_le` 把目標化成兩個不等式：
  1. `-(|a| + |b|) ≤ a + b`：左邊等於 `-|a| + -|b|`，而 `-|a| ≤ a`、`-|b| ≤ b`，兩式相加。
  2. `a + b ≤ |a| + |b|`：`a ≤ |a|`、`b ≤ |b|`，兩式相加。

- **Lean 證明逐段解說**：

```lean
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [Ring.neg_add]
    refine add_le_add ?_ ?_
    · have hh := neg_le_neg (neg_le_abs_self a)
      rwa [Ring.neg_neg] at hh
    · have hh := neg_le_neg (neg_le_abs_self b)
      rwa [Ring.neg_neg] at hh
  · exact add_le_add (le_abs_self a) (le_abs_self b)
```

  - `abs_le.mpr`：用 `abs_le` 的 ⇐ 方向（`.mpr`），目標變成 `-(|a|+|b|) ≤ a + b ∧ a + b ≤ |a| + |b|`，再用 `⟨?_, ?_⟩` 拆成兩個子目標。
  - 第一個子目標：`rw [Ring.neg_add]` 把 `-(|a| + |b|)` 改寫成 `-|a| + -|b|`。`add_le_add`（本章引理：`a ≤ b`、`c ≤ d` ⇒ `a + c ≤ b + d`）把它拆成 `-|a| ≤ a` 與 `-|b| ≤ b`，各自用「`-x ≤ |x|` 取負號再消去雙重負號」證明。對應紙筆第 1 步。
  - 第二個子目標：直接 `add_le_add` 兩條 `le_abs_self`。對應第 2 步。

  整個證明完全沒有展開 `abs` 的定義——所有關於 `if` 的細節都被 `abs_le`、`le_abs_self`、`neg_le_abs_self` 包起來了。這是良好的「抽象介面」設計。

## 其他定理一覽

**序的基本性質與加法**

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `le_of_lt`、`lt_irrefl` | `a < b ⇒ a ≤ b`；`¬ a < a` | 取 `<` 定義的分量 |
| `zero_lt_one` | `0 < 1` | `⟨zero_le_one, zero_ne_one⟩` |
| `add_le_add_right` | `a ≤ b ⇒ a + c ≤ b + c` | 公理（左版）＋加法交換 |
| `add_le_add` | `a ≤ b`、`c ≤ d` ⇒ `a + c ≤ b + d` | 先右加再左加，`le_trans` |
| `add_nonneg`、`add_pos` | 非負（正）數相加非負（為正） | 加法保序＋遞移 |
| `le_add_of_nonneg_right`、`le_add_of_nonneg_left` | `0 ≤ b ⇒ a ≤ a + b`；`0 ≤ a ⇒ b ≤ a + b` | 加法保序後 `rwa [add_zero]` |
| `add_eq_zero_of_nonneg` | 兩個非負數和為 0 ⇒ 兩者皆 0 | 由 `a ≤ a+b = 0` 與反對稱 |
| `sub_le_self`、`sub_nonneg`、`sub_pos`、`sub_lt_self` | `0 ≤ b ⇒ a−b ≤ a`；`b ≤ a ⇒ 0 ≤ a−b`；`b < a ⇒ 0 < a−b`；`0 < ε ⇒ a−ε < a` | 兩邊加 `−b` 後改寫 |
| `lt_of_sub_pos`、`le_of_sub_nonneg'`、`lt_of_neg_sub_pos` | 上面幾條的反方向 | 兩邊加回 `a` |
| `lt_of_lt_of_le`、`lt_of_le_of_lt`、`lt_trans` | `<` 與 `≤` 混合的遞移 | `≤` 部分用 `le_trans`，「不相等」部分用反對稱反證 |
| `add_lt_add_right`、`add_lt_add_left`、`add_lt_add_of_lt_of_le` | 嚴格不等式兩邊加同數仍嚴格 | `≠` 部分用加法消去律 |
| `lt_add_one`、`lt_add_of_pos` | `a < a + 1`；`0 < e ⇒ a < a + e` | 若相等則推出 `0 = 1` |
| `le_of_not_lt`、`lt_of_not_ge` | `¬ a < b ⇒ b ≤ a`；`¬ a ≤ b ⇒ b < a` | `le_total` 加上 `em (a = b)` |
| `le_of_add_le_add_right` | `a + c ≤ b + c ⇒ a ≤ b` | 用 `by_contra`（第 2 章）反證 |
| `lt_of_add_lt_add_left`、`lt_of_sub_lt_sub` | 從加／減後的嚴格不等式還原 | 兩邊加 `−a` |
| `le_of_eq` | `a = b ⇒ a ≤ b` | `h ▸ le_refl a` |
| `neg_nonneg`、`neg_nonpos`、`neg_le_neg`、`neg_lt_neg` | 取負號反轉不等號 | 兩邊加上 `−a`、`−b` |
| `neg_pos_of_neg`、`neg_neg_of_pos` | 負數的相反數為正；正數的相反數為負 | 同上 |
| `eq_zero_of_add_self` | `a + a = 0 ⇒ a = 0`（有序域的「特徵」不是 2） | 先證 `a = −a`，再分正負用反對稱 |

**乘法、倒數、除法**

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `mul_le_mul_right` | `a ≤ b`、`0 ≤ c` ⇒ `a·c ≤ b·c` | 公理＋乘法交換 |
| `mul_nonneg`、`mul_pos` | 非負（正）數相乘非負（為正） | 乘法保序；「≠ 0」用 `mul_eq_zero` |
| `npow_nonneg` | `0 ≤ s ⇒ 0 ≤ sⁿ` | 對 `n` 歸納 |
| `mul_nonpos_left`、`mul_nonpos_right`、`mul_nonneg_of_nonpos`、`mul_pos_of_neg` | 正負號規則（負×正 ≤ 0、負×負 ≥ 0 等） | 化成 `−a` 的情況 |
| `mul_right_cancel` | `c ≠ 0`、`ac = bc` ⇒ `a = b` | 兩邊乘 `inv c` |
| `mul_lt_mul_right`、`mul_lt_mul_left` | 乘上正數保持嚴格不等 | `≤` 部分用公理、`≠` 部分用消去 |
| `inv_pos` | `0 < a ⇒ 0 < inv a` | 若 `inv a ≤ 0`，則 `1 = inv a · a ≤ 0`，與 `0 ≤ 1`、`0 ≠ 1` 矛盾（用 `exfalso`） |
| `inv_le_inv` | `0 < a ≤ b ⇒ inv b ≤ inv a`（倒數反序） | 兩邊依序乘上 `inv b`、`inv a` |
| `inv_one`、`inv_half_add_half` | `inv 1 = 1`；`inv(1+1) + inv(1+1) = 1` | `inv_mul_cancel`；分配律 |
| `div_mul_cancel`、`div_pos` | `(a/b)·b = a`；正數相除為正 | 展開除法；`mul_pos`＋`inv_pos` |
| `sq_le_self` | `0 ≤ a ≤ 1 ⇒ a² ≤ a` | `a ≤ 1` 兩邊乘 `a` |
| `inv_sub_inv` | `x⁻¹ − y⁻¹ = −(x − y)(x⁻¹y⁻¹)` | `ring_ac` 重排後代入 `x·x⁻¹ = 1` |

**絕對值、min／max、一半**

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `abs_of_nonneg`、`abs_of_nonpos` | `0 ≤ x ⇒ |x| = x`；`x ≤ 0 ⇒ |x| = −x` | `show` 展開後用 `ite_eq_left`／`ite_eq_right` |
| `abs_neg`、`abs_nonneg`、`le_abs_self`、`neg_le_abs_self` | `|−x| = |x|`、`0 ≤ |x|`、`x ≤ |x|`、`−x ≤ |x|` | 對 `x` 的正負分情況 |
| `abs_sub_of_le` | `x ≤ y ⇒ |x − y| = y − x` | `x − y = −(y − x)` 再 `abs_neg` |
| `abs_mul` | `|ab| = |a|·|b|` | 對 `a`、`b` 的正負分四種情況 |
| `abs_pos_of_ne`、`abs_inv` | `x ≠ 0 ⇒ 0 < |x|`；`|x⁻¹| = |x|⁻¹` | 分情況；左消去 `|x|` 並用 `abs_mul` |
| `abs_abs_sub_le` | **反向三角不等式** `||a| − |b|| ≤ |a − b|` | 兩次三角不等式（`a = (a−b)+b`、`b = −(a−b)+a`），再用 `abs_le` |
| `abs_sub_self_lt`、`abs_sub_lt_of_mem`、`abs_sub_lt_of_lt` | 落在 `s` 附近的區間 ⇒ `|y − s| < δ` | 分 `s ≤ y`、`y ≤ s` 兩種情況 |
| `lt_of_abs_sub_lt_lo`、`lt_of_abs_sub_lt_hi` | `|y − L| < ε ⇒ L − ε < y < L + ε` | 用 `le_abs_self`／`neg_le_abs_self`，以及 `ring_ac_cancel` 化簡 |
| `abs_sub_le_right`、`abs_sub_le_left`、`abs_sub_lt_right`、`abs_sub_lt_left` | 越靠近 `a` 的點，`|t − a|` 越小 | 拆掉絕對值後加法保序 |
| `min_le_left`、`min_le_right`、`lt_min` | `min a b ≤ a, b`；`a < b, c ⇒ a < min b c` | `em` 分情況後 `ite_eq_left/right` |
| `le_max_left`、`le_max_right`、`max_lt`、`max_le`、`max_eq_left`、`max_eq_right` | `max` 的對應性質 | 同上；`max_eq_*` 用反對稱 |
| `one_add_one_pos` | `0 < 1 + 1` | `0 < 1 ≤ 1 + 1` |
| `half_pos`、`half_add`、`inv_two_lt_one`、`half_lt_self` | `0 < ε ⇒ 0 < ε/2`；`ε/2 + ε/2 = ε`；`1/2 < 1`；`0 < ε ⇒ ε/2 < ε` | 用 `inv_pos`、`inv_half_add_half`、`inv_le_inv` |

## 本章值得注意的 Lean 寫法

- **`class … extends Field F, LE F`**：同時繼承一個自己定義的類別與一個 core 的符號類別，取得 `≤`。
- **用 `instance` 定義 `<`**：`instance : LT F := ⟨fun a b => a ≤ b ∧ a ≠ b⟩`。所以 `h : a < b` 可以直接用 `h.left`、`h.right`；證明 `a < b` 就給一個 `⟨_, _⟩`。
- **`refine ⟨…, ?_⟩` 然後 `intro heq`**：證明嚴格不等式的標準套路——`≤` 部分直接給，`≠` 部分（＝「`=` 推出 `False`」）用 `intro` 拿到等式再推矛盾。
- **`rwa [...] at h`**：`rw` 之後立刻 `assumption`（在假設中找一個與目標完全相同的來結束）。
- **`exfalso`**：把目標換成 `False`（「從矛盾推出任何事」）。`inv_pos` 用它處理「不可能的情況」。
- **`Ne.symm`**：把 `a ≠ b` 翻成 `b ≠ a`。
- **`h ▸ e`**：用等式 `h : a = b` 改寫 `e` 的型別。`le_of_eq` 寫成 `h ▸ le_refl a`：把 `a ≤ a` 中的 `a` 換成 `b`，得 `a ≤ b`。
- **`attribute [local instance] Classical.propDecidable`**：在本段把「所有命題都可判定」設成實例，才能寫 `if 0 ≤ x then …`。
- **`noncomputable def`**：不可執行的定義（因為用了古典可判定性）。
- **`ite_eq_left`／`ite_eq_right`**：Lean core 打開 `if` 的引理；本章總是先 `show (if … then … else …) = …` 把定義展開，再用它們改寫。
- **`le_trans _ _ _ h1 h2`**：類別欄位 `le_trans` 的三個元素是明確參數，用 `_` 讓 Lean 推斷。
- **`cases le_total 0 a with | inl h => … | inr h => …`**：有序域裡最常見的分情況方式（`0 ≤ a` 或 `a ≤ 0`）。需要「等於或不等於」時則用 `em (a = b)`（第 2 章）。
- **`ring_ac`、`ring_ac_cancel`、`ring_ac_cancel_left`**：第 3 章的迷你正規化巨集，本章還在用（例如 `inv_sub_inv`、`lt_of_abs_sub_lt_lo`、`abs_abs_sub_le`），因為 `grind` 要到第 5 章才接上。
- **同一個 `namespace` 開關好幾次**：本檔把 `namespace LinearOrderedField … end LinearOrderedField` 分成好幾段（基本性質、上確界前置、√2 前置、ε-δ 基礎設施），每段各自 `open` 需要的命名空間，方便閱讀分組。

## 小結

本章用 7 條公理定義線性有序域，推出加乘保序、正負號、倒數、絕對值、`min`／`max`、`half` 等全套不等式工具，並以 `abs_le` 為樞紐證出三角不等式與反向三角不等式。直接 `import Minilib.Order` 的是第 5 章（`Grind`，把 `LinearOrderedField` 接上 `grind` 的線性不等式推理）與第 52 章（`Calculus`）；實數（第 12 章）、極限（第 13 章）乃至整個分析部分，都是「某個 `LinearOrderedField` 實例」加上本章的定理。
