# 第 3 章　Algebra：么半群、群、環、域的公理與基本定理

> 原始檔：`Minilib/Algebra.lean`（約 616 行）　依賴：`Logic`（第 2 章）　新增公理：無（各型別類別的**欄位**就是該結構的公理；另外沿用第 2 章的 `em`）

## 本章重點

- 本章用 Lean 的**型別類別**（type class，一種「規格書」：列出某種代數結構必須提供哪些運算、滿足哪些性質）定義了四層代數結構：`Monoid`（么半群）→ `Group`（群）；`Ring`（環）→ `CommRing`（交換環）→ `Field`（域）。
- 每個類別的**欄位**（例如 `mul_assoc`、`add_left_neg`、`mul_inv_cancel`）就是該結構的公理；其他常見性質——右反元素、消去律、`a * 0 = 0`、`-(-a) = a`——都**不是公理而是定理**，本章一一證出來。招牌例子是 `Group.mul_right_inv`（由「左反元素」推出「右反元素」）和 `Ring.mul_zero`（由分配律推出「乘以零得零」）。
- 本章還提供一個自製的迷你自動化工具 **`ring_ac`**（巨集，macro）以及它的兩個變體 `ring_ac_cancel`、`ring_ac_cancel_left`，用來自動證明交換環上的展開式恆等式。第 5 章（`Grind`）之前的模組都靠它。
- 最後在「任意域」上證明了**二次方程求根公式** `Field.quadratic_eq_zero_iff`、**Vieta 公式**（根與係數關係）和二次式的因式分解。
- 第 4 章（`Order`）的有序域、第 35 章（`GroupHom`）、第 36 章（`RingHom`）都直接建立在本章的類別上；可以說全書所有「代數運算」的規則都來自這裡。

## 數學背景

### 代數結構是「規則的組合包」

國中開始我們就在用 `a + b = b + a`、`a(b + c) = ab + ac` 之類的規則，但很少問：「這些規則中，哪些是**最基本**的，哪些可以從別的推出來？」抽象代數就是把常用規則整理成幾組**公理**，然後只從公理推導。好處是：只要某個東西（整數、實數、矩陣、多項式、模 n 的餘數……）滿足那幾條公理，所有推出來的定理就自動對它成立。

本章的結構（只列公理，括號裡是它的直覺）：

| 結構 | 運算 | 公理（＝類別欄位） | 例子 |
|---|---|---|---|
| 么半群 Monoid | `*`、單位元 `one` | 結合律、左右單位元 | 自然數的乘法、字串串接 |
| 群 Group | 么半群 + 反元素 `inv` | **只要求左反元素** `inv a * a = one` | 非零實數的乘法、旋轉 |
| 環 Ring | `+`、`*`、`0`、`1`、`-` | 加法結合／交換、`a + 0 = a`、`-a + a = 0`；乘法結合、左右單位元；左右分配律；`0 ≠ 1` | 整數、矩陣 |
| 交換環 CommRing | 環 + 乘法交換 | `a * b = b * a` | 整數、多項式 |
| 域 Field | 交換環 + 倒數 `inv` | `a ≠ 0 → a * inv a = 1` | 有理數、實數、複數 |

幾個值得注意的設計：

1. **群只要求左反元素**。右反元素 `a * inv a = one` 是定理（`Group.mul_right_inv`）。
2. **環的 `0 * a = 0` 不是公理**。它由分配律加上消去律證出（`Ring.zero_mul`、`Ring.mul_zero`）。
3. **環包含 `0 ≠ 1`**。這排除了「只有一個元素的零環」。有些教科書不要求這條，Minilib 選擇把它列進 `Ring`。
4. **域的 `inv 0` 沒有規定**。`mul_inv_cancel` 只說 `a ≠ 0` 時 `a * inv a = 1`，對 `inv 0` 是什麼完全沒說。
5. `Ring` **沒有**繼承 `Monoid`：環自己重新列出了乘法的結合律與單位元。所以 `Monoid.one_mul` 和 `Ring.one_mul` 是兩個不同的名字。

### 「公理少一點，定理多一點」

為什麼不把 `0 * a = 0` 也直接當公理？因為公理是「無條件相信」的東西，Lean 不會檢查。公理越少，「信任面」越小，也越不容易不小心寫出互相矛盾的公理。專案的開發者指南也明確把「環的 `zero_mul`、群的右反元素等不列為公理」列為一個設計決策。

### 二次方程與「2」

國中學的求根公式 `x = (-b ± √(b² - 4ac)) / 2a`，在任何域上都對，只要：(1) `2 ≠ 0`（例如在「模 2 的世界」裡 `1 + 1 = 0`，公式就壞掉了）；(2) 判別式 `b² - 4ac` 真的有平方根 `s`。抽象的域裡沒有字面值 `2`，所以本章用一個變數 `t` 再加上假設 `t = 1 + 1` 來代表 2。

## 定義與符號

### 字面值 `0` 和 `1`

```lean
/-- 有零元的型別可寫 `0`。 -/
scoped instance {R : Type} [Zero R] : OfNat R 0 := ⟨Zero.zero⟩

/-- 有單位元的型別可寫 `1`。 -/
scoped instance {R : Type} [One R] : OfNat R 1 := ⟨One.one⟩
```

先解釋幾個名詞：

- **實例**（`instance`）：告訴 Lean「某型別滿足某個型別類別」的具體證據。之後 Lean 會在需要時**自動找到**它（這個自動搜尋叫「型別類別推導」，instance resolution）。
- `[Zero R]`：方括號表示「R 需要有一個 `Zero` 的實例」，Lean 會自動去找。`Zero`、`One` 是 Lean core 內建的小類別，各只有一個欄位（`Zero.zero`、`One.one`）。
- `OfNat R 0`：Lean 規定，你在程式裡寫數字 `0` 時，它其實是 `OfNat.ofNat 0`，需要一個 `OfNat R 0` 的實例才知道「R 型別的 0 是什麼」。這兩行說：「只要 R 有 `Zero`，那麼在 R 裡寫的 `0` 就是 `Zero.zero`」。
- `scoped`：這個實例只在 `namespace Minilib` 內部、或使用者寫了 `open Minilib` 之後才生效，不會污染其他程式。
- `⟨Zero.zero⟩`：用匿名建構子造出這個實例（`OfNat` 只有一個欄位）。

為什麼要這麼麻煩？開發者指南記錄了一個「最隱蔽的坑」：`rw` 做的是**字面上的比對**，如果類別欄位寫 `Zero.zero`、定理裡卻寫 `0`（＝`OfNat.ofNat …`），兩者雖然「算起來相等」，`rw` 卻認不出是同一個東西而失敗。先宣告這兩個實例，讓類別欄位和定理裡的 `0`、`1` 產生**完全相同的詞項**，這個問題就消失了。

### 自然數冪 `npow`

```lean
def npow {R : Type} [Mul R] [One R] (a : R) : Nat → R
  | 0 => One.one
  | n + 1 => npow a n * a
```

- 用**模式比對**（pattern matching）遞迴定義：`a⁰ = 1`，`aⁿ⁺¹ = aⁿ · a`。
- 只需要乘法 `[Mul R]` 和單位元 `[One R]`，所以么半群、環都能用。
- `npow_zero`、`npow_succ` 兩個定理就是把這兩條定義寫成可以 `rw` 的等式，證明都是 `rfl`（「按定義就相等」）。

### 么半群 `Monoid`

```lean
class Monoid (G : Type) extends Mul G where
  one : G
  mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul : ∀ a : G, one * a = a
  mul_one : ∀ a : G, a * one = a
```

- `class Monoid (G : Type)`：定義一個型別類別。「`G` 是么半群」就寫成 `[Monoid G]`。
- `extends Mul G`：繼承 core 的 `Mul` 類別，因此自動得到乘法 `*`（`Mul` 只有一個欄位 `mul : G → G → G`）。
- `one : G`：一個**資料欄位**，指定單位元是誰。
- `mul_assoc`、`one_mul`、`mul_one`：**命題欄位**，也就是公理。它們的型別是 `Prop`，要建立 `Monoid` 的實例時必須**提供證明**。
- 注意 `a * b * c` 在 Lean 中是**左結合**的，也就是 `(a * b) * c`。

這是全書最重要的觀念之一：**class 的欄位可以同時是「資料」（運算、特殊元素）和「證明」（公理）**。當你寫 `variable {G : Type} [Monoid G]`，就等於說「設 G 是任意一個么半群」，之後就能用 `Monoid.mul_assoc` 這些公理，而且證出來的定理對**所有**么半群都成立。

```lean
attribute [simp] Monoid.one_mul Monoid.mul_one
```

這行把兩條公理標記為 `simp` 引理（`simp` 化簡時會自動使用的改寫規則）。

```lean
namespace Monoid
variable {G : Type} [Monoid G]
/-- 么半群給出 `One` 實例（供 `npow` 使用）。 -/
instance : One G := ⟨one⟩
```

- `namespace Monoid`：之後定義的名字都會變成 `Monoid.xxx`，而且在這個命名空間裡可以直接寫 `one`、`mul_assoc` 而不用加 `Monoid.`。
- `variable {G : Type} [Monoid G]`：宣告「本段所有定理都有這兩個參數」，省得每個定理重寫。
- `instance : One G := ⟨one⟩`：讓么半群自動有 core 的 `One` 實例，`npow` 才能用。

### 群 `Group`

```lean
class Group (G : Type) extends Monoid G where
  inv : G → G
  mul_left_inv : ∀ a : G, inv a * a = one
```

- `extends Monoid G`：群就是「么半群再加上……」，繼承了 `one`、`mul_assoc` 等全部欄位。
- `inv : G → G`：反元素函式（資料）。
- `mul_left_inv`：唯一新增的公理——**左**反元素。

### 環 `Ring`

```lean
class Ring (R : Type) extends Zero R, One R, Add R, Mul R, Neg R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  add_left_neg : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  zero_ne_one : (0 : R) ≠ 1
```

- `extends Zero R, One R, Add R, Mul R, Neg R`：一次繼承五個 core 的「運算類別」，取得 `0`、`1`、`+`、`*`、負號 `-a`。
- 加法部分的四條：結合、交換、右單位元 `a + 0 = a`、**左**加法反元素 `-a + a = 0`。（`0 + a = a`、`a + -a = 0` 都是定理。）
- 乘法部分的三條：結合、左右單位元。
- 兩條分配律：左分配 `a(b+c) = ab + ac` 與右分配 `(a+b)c = ac + bc`（因為一般環的乘法不交換，兩條都要）。
- `zero_ne_one : (0 : R) ≠ 1`：這裡必須寫 `(0 : R)` 標明型別，否則 Lean 會把 `0` 猜成自然數（開發者指南提到的另一個坑）。

在 `namespace Ring` 裡，**減法**用定義的方式加進來：

```lean
/-- 減法。 -/
instance : HSub R R R := ⟨fun a b => a + -b⟩

theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
```

`HSub` 是 core 的「減法」類別（H 表示 heterogeneous，允許三個型別不同，這裡全是 R）。所以在本庫，`a - b` **按定義就是** `a + -b`，`sub_eq_add_neg` 用 `rfl` 證明。

另外還定義了平方：

```lean
/-- 平方。 -/
def sq (a : R) : R := a * a
```

### 交換環 `CommRing` 與域 `Field`

```lean
class CommRing (R : Type) extends Ring R where
  mul_comm : ∀ a b : R, a * b = b * a

class Field (F : Type) extends CommRing F where
  inv : F → F
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1
```

- `CommRing`：環＋乘法交換律。
- `Field`：交換環＋倒數函式 `inv`，以及「非零元素乘上自己的倒數等於 1」。（注意 `Field.inv` 和 `Group.inv` 是兩個不同的東西。）
- 在 `namespace Field` 裡定義除法：`instance : Div F := ⟨fun a b => a * inv b⟩`，也就是 `a / b` 按定義是 `a * inv b`（`div_eq_mul_inv` 用 `rfl` 證明）。

### 迷你自動化：`ring_ac` 巨集

本庫不依賴 Mathlib，所以沒有 Mathlib 那個萬能的 `ring` tactic。本章自己做了一個簡化版：

```lean
macro "ring_ac" : tactic => `(tactic| (
  simp only [Ring.sub_eq_add_neg, Ring.left_distrib, Ring.right_distrib,
    Ring.neg_add, Ring.neg_mul, Ring.mul_neg, Ring.neg_neg, Ring.neg_zero,
    Ring.mul_zero, Ring.zero_mul, Ring.mul_one, Ring.one_mul, Ring.add_zero, Ring.zero_add,
    Ring.mul_assoc,
    Ring.add_assoc, Ring.add_comm, CommRing.add_left_comm,
    CommRing.mul_comm, CommRing.mul_left_comm]))
```

- **巨集**（`macro`）：一種「文字代換」。`macro "ring_ac" : tactic => …` 的意思是：定義一個新的 tactic 名叫 `ring_ac`，每當你寫 `ring_ac`，Lean 就把它換成右邊那段 tactic。`` `(tactic| …) `` 是「一段 tactic 語法」的引號寫法。
- 展開後其實就是一個 `simp only [一長串引理]`。`simp only` 只用你列出的改寫規則反覆改寫目標，直到不能再改。這串規則分四組：
  1. **把減法換成加負號**：`sub_eq_add_neg`。
  2. **展開分配律**：`left_distrib`、`right_distrib`。
  3. **把負號推到單項式外面**：`neg_add`（`-(a+b) = -a + -b`）、`neg_mul`、`mul_neg`、`neg_neg`、`neg_zero`；並清掉 `0` 和 `1`：`mul_zero`、`zero_mul`、`mul_one`、`one_mul`、`add_zero`、`zero_add`。
  4. **用結合律、交換律排序**：`mul_assoc`、`add_assoc` 把括號全部往右推；`add_comm`、`add_left_comm`、`mul_comm`、`mul_left_comm` 把各項排成固定順序。
- 交換律 `a + b = b + a` 如果無限制地套用會無限循環，但 `simp` 對這類「排列型」規則有特別處理（稱為**有序改寫**，ordered rewriting）：只有改寫後「變小」（依某個內部順序）才會套用。配合「左交換律」`a + (b + c) = b + (a + c)`，最後每個和式都會被排成唯一的標準順序。所以若等式兩邊真的是同一個多項式，就會被化成一模一樣的式子，`simp` 便自動用 `rfl` 結束。
- **限制：不會消去**。`x + -x` 不會自動變成 `0`，因為 `x` 和 `-x` 在排序後不一定相鄰，而且清單裡也沒有 `add_right_neg`。

為了處理需要消去的情況，本章再提供兩個巨集，搭配兩條輔助定理：

```lean
theorem eq_of_eq_add_cancel {R : Type} [Ring R] {a b : R} (t : R)
    (h : a = b + (t + -t)) : a = b := by
  rw [h, add_right_neg, add_zero]

macro "ring_ac_cancel " t:term : tactic =>
  `(tactic| (apply Ring.eq_of_eq_add_cancel $t; ring_ac))

macro "ring_ac_cancel_left " t:term : tactic =>
  `(tactic| (apply Ring.eq_of_add_cancel_eq $t; ring_ac))
```

- `t:term`：巨集接受一個參數 `t`（一個 Lean 式子），在右邊用 `$t` 插入。
- `ring_ac_cancel t`：當**左邊**展開後會出現 `t` 與 `-t`、右邊卻沒有時使用。做法很聰明：先 `apply eq_of_eq_add_cancel t`，把目標 `a = b` 換成 `a = b + (t + -t)`；這樣右邊也出現 `t` 和 `-t`，兩邊就能被 `ring_ac` 化成相同的標準形，**不必真的消去**。
- `ring_ac_cancel_left t`：反過來，**右邊**有 `t` 與 `-t` 時，在左邊補上 `t + -t`（用 `eq_of_add_cancel_eq`）。
- `t` 也可以是多項的和，一次處理好幾對。

例子：`Field.complete_square` 的證明就是 `rw [ht]; ring_ac_cancel_left (b * b)`——配方後右邊會出現 `b*b` 與 `-(b*b)`，所以在左邊補上 `b*b + -(b*b)`。

> 後記：第 5 章（`Grind`）接上 Lean core 的 `grind` 之後，之後的模組都改用 `grind`；`ring_ac` 系列只剩第 3、4 章內部使用，因為這兩章在 `Grind` 之前，還不能用 `grind`。

## 招牌定理精講

### 定理：`Minilib.Group.mul_right_inv`

- **Lean 敘述**：

```lean
theorem mul_right_inv (a : G) : a * inv a = one :=
```

- **白話翻譯**：
  - 背景參數（來自 `variable`）：`G` 是任意一個群。
  - `(a : G)`：群裡任意一個元素。
  - 結論：`a` 乘上自己的反元素（放在**右邊**）也等於單位元。
  - 一句話：**群公理只要求左反元素，右反元素自動成立。**

- **證明思路**：先證**左消去律**（`mul_left_cancel`）：若 `a * x = a * y`，則 `x = y`——兩邊左乘 `inv a` 即可。然後要證 `a * inv a = one`，只要證明兩邊左乘 `inv a` 後相等：
  `inv a * (a * inv a) = (inv a * a) * inv a = one * inv a = inv a = inv a * one`。
  再由左消去律得 `a * inv a = one`。

- **Lean 證明逐段解說**：

  先看左消去律，它是一條 `calc` 鏈（`calc` 讓你一步一步寫等式鏈，每步附上理由）：

```lean
theorem mul_left_cancel (a x y : G) (h : a * x = a * y) : x = y :=
  calc x = one * x := (one_mul x).symm
    _ = (inv a * a) * x := by rw [mul_left_inv]
    _ = inv a * (a * x) := mul_assoc _ _ _
    _ = inv a * (a * y) := by rw [h]
    _ = (inv a * a) * y := (mul_assoc _ _ _).symm
    _ = one * y := by rw [mul_left_inv]
    _ = y := one_mul y
```

  - 每一行 `_ = 新式子 := 理由`，`_` 代表上一行的右邊。
  - `(one_mul x).symm`：公理 `one_mul x : one * x = x` 反過來用（`.symm` 交換等號兩邊）。
  - `mul_assoc _ _ _`：`_` 讓 Lean 自己推斷三個參數。
  - 對應紙筆：`x = 1·x = (a⁻¹a)x = a⁻¹(ax) = a⁻¹(ay) = (a⁻¹a)y = 1·y = y`。

  接著是本定理：

```lean
  mul_left_cancel (inv a) (a * inv a) one
    (by rw [← mul_assoc, mul_left_inv, one_mul, mul_one])
```

  - 套用左消去律，取「消去的元素」為 `inv a`、`x = a * inv a`、`y = one`。於是只需提供 `inv a * (a * inv a) = inv a * one` 的證明。
  - `rw [← mul_assoc, …]`：`←` 表示**反方向**使用等式。依序改寫：
    1. `← mul_assoc`：`inv a * (a * inv a)` → `inv a * a * inv a`。
    2. `mul_left_inv`：`inv a * a` → `one`，得 `one * inv a`。
    3. `one_mul`：→ `inv a`。
    4. `mul_one`：右邊 `inv a * one` → `inv a`。兩邊相同，`rw` 自動以 `rfl` 結束。

### 定理：`Minilib.Ring.mul_zero`

- **Lean 敘述**：

```lean
@[simp] theorem mul_zero (a : R) : a * 0 = 0 := by
```

- **白話翻譯**：
  - 背景：`R` 是任意一個環。
  - `(a : R)`：環裡任意元素。
  - 結論：任何數乘以零都是零。
  - `@[simp]`：同時把它登記為 `simp` 會自動使用的改寫規則。
  - 一句話：**「乘以零得零」不是公理，而是分配律的結果。**

- **證明思路**：
  1. 由分配律，`a·0 + a·0 = a·(0 + 0) = a·0 = a·0 + 0`。
  2. 兩邊都是「`a·0` 加上某個東西」，用**加法左消去律**（`add_left_cancel`：`a + x = a + y ⇒ x = y`）消掉左邊的 `a·0`，得 `0 = a·0`。

- **Lean 證明逐段解說**：

```lean
  have h : a * 0 + 0 = a * 0 + a * 0 := by
    rw [add_zero, ← left_distrib, add_zero]
  exact (add_left_cancel _ _ _ h).symm
```

  - `have h : … := by …`：先建立中間結果 `a·0 + 0 = a·0 + a·0`。證明用三次改寫：
    1. `add_zero`：左邊 `a * 0 + 0` → `a * 0`，目標變 `a * 0 = a * 0 + a * 0`。
    2. `← left_distrib`：把右邊 `a * 0 + a * 0` 合併回 `a * (0 + 0)`。
    3. `add_zero`：`0 + 0` → `0`，目標變 `a * 0 = a * 0`，自動結束。
  - `add_left_cancel _ _ _ h`：從 `a*0 + 0 = a*0 + a*0` 消去 `a*0`，得到 `0 = a * 0`；再 `.symm` 翻成 `a * 0 = 0`。對應紙筆第 2 步。

  `zero_mul`（`0 * a = 0`）的證明完全對稱，只是改用右分配律 `right_distrib`。

### 定理：`Minilib.Field.quadratic_eq_zero_iff`

- **Lean 敘述**：

```lean
theorem quadratic_eq_zero_iff {t a b c s x : F} (ht : t = 1 + 1) (h2 : t ≠ 0) (ha : a ≠ 0)
    (hs : b * b - t * t * a * c = s * s) :
    a * x * x + b * x + c = 0 ↔ x = (-b + s) / (t * a) ∨ x = (-b - s) / (t * a) := by
```

- **白話翻譯**：
  - `F`：任意一個域（實數、有理數、複數、有限域……）。
  - `t`、`ht : t = 1 + 1`：`t` 代表「2」。
  - `h2 : t ≠ 0`：在這個域裡 2 不是 0（排除「特徵為 2」的域）。
  - `ha : a ≠ 0`：真的是二次方程。
  - `hs : b·b − t·t·a·c = s·s`：判別式 `b² − 4ac` 有一個平方根 `s`。
  - 結論：`ax² + bx + c = 0` 若且唯若 `x = (−b + s)/(2a)` 或 `x = (−b − s)/(2a)`。
  - 一句話：**任意域上（只要 2 ≠ 0 且判別式有平方根）的二次方程求根公式**，而且是「若且唯若」：不只公式給出的是根，所有根也都是這兩個。

- **證明思路**：
  1. **配方**（`complete_square`）：`4a·(ax² + bx + c) = (2ax + b)² − (b² − 4ac)`。
  2. 令 `y = 2ax + b`。「`x = (y − b)/(2a)`」等價於「`2ax + b = y`」（`hsolve`）。所以兩個根的條件可改寫成 `2ax + b = s` 或 `2ax + b = −s`。
  3. （⇒）若 `ax²+bx+c = 0`，配方式左邊為 0，所以 `(2ax+b)² = b² − 4ac = s²`。在域中 `y² = s² ⇒ y = s 或 y = −s`（`eq_or_eq_neg_of_mul_self_eq`，因為 `(y−s)(y+s) = 0` 而域沒有零因子）。
  4. （⇐）若 `2ax + b = ±s`，則 `(2ax+b)² = s² = b² − 4ac`，配方式右邊為 0，所以 `4a·(ax²+bx+c) = 0`；因為 `4a ≠ 0`，得 `ax²+bx+c = 0`。

- **Lean 證明逐段解說**：

  **第一段：準備「非零」的事實。**

```lean
  have h2a : t * a ≠ 0 := fun h => by
    cases mul_eq_zero _ _ h with
    | inl h' => exact h2 h'
    | inr h' => exact ha h'
  have h4a : t * t * a ≠ 0 := fun h => by
    rw [mul_assoc] at h
    cases mul_eq_zero _ _ h with
    | inl h' => exact h2 h'
    | inr h' => exact h2a h'
```

  - `h2a`：`2a ≠ 0`。`≠` 的意思是「`= → False`」，所以用 `fun h => …` 假設 `t * a = 0`。`mul_eq_zero`（本章定理：域中 `ab = 0 ⇒ a = 0 ∨ b = 0`）分成兩種情況，各自與 `h2`、`ha` 矛盾。
  - `h4a`：`4a ≠ 0`，同樣手法。`rw [mul_assoc] at h` 是在**假設** `h` 裡改寫（`at h`），把 `t * t * a` 變成 `t * (t * a)`。

  **第二段：「除以 2a」的工具。**

```lean
  have hdiv : ∀ y, y / (t * a) * (t * a) = y := fun y => by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel _ h2a, mul_one]
  -- `x = (y − b)/(ta)` ⇔ `tax + b = y`
  have hsolve : ∀ y, x = (y - b) / (t * a) ↔ t * a * x + b = y := by
    intro y
    constructor
    · intro hx
      rw [hx, mul_comm, hdiv, sub_add_cancel]
    · intro hy
      apply mul_left_cancel (t * a) h2a
      rw [mul_comm (t * a) ((y - b) / (t * a)), hdiv, ← hy, add_sub_cancel]
```

  - `hdiv`：`(y / 2a) · 2a = y`。
  - `hsolve`：對應紙筆第 2 步。`constructor` 把 `↔` 拆成兩個方向，用 `·`（bullet）分別證明。⇐ 方向用 `Field.mul_left_cancel`（非零元素可以左消去），把目標換成「兩邊乘上 `t * a` 後相等」。

  **第三段：把根的形式改寫成 `2ax + b = ±s`。**

```lean
  have e1 : -b + s = s - b := by ring_ac
  have e2 : -b - s = -s - b := by ring_ac
  rw [e1, e2, hsolve, hsolve]
```

  - `e1`、`e2`：簡單的交換律，`ring_ac` 自動證明。
  - 改寫後，目標變成 `a*x*x + b*x + c = 0 ↔ t*a*x + b = s ∨ t*a*x + b = -s`。

  **第四段：⇒ 方向。**

```lean
  constructor
  · intro hq
    apply eq_or_eq_neg_of_mul_self_eq
    have h := complete_square ht a b c x
    rw [hq, mul_zero] at h
    rw [← hs]
    exact sub_eq_zero h.symm
```

  - `apply eq_or_eq_neg_of_mul_self_eq`：目標是 `y = s ∨ y = −s`，這條引理說只要 `y * y = s * s` 就行，於是目標變成 `(tax+b)(tax+b) = s*s`。
  - `complete_square` 給出配方等式；用 `hq`（方程式 = 0）和 `mul_zero` 改寫，得 `h : 0 = (tax+b)² − (b² − t²ac)`。
  - `rw [← hs]`：把目標右邊 `s * s` 換回 `b*b − t*t*a*c`。
  - `sub_eq_zero`（`a − b = 0 ⇒ a = b`）收尾。對應紙筆第 3 步。

  **第五段：⇐ 方向。**

```lean
  · intro hy
    have hsq : (t * a * x + b) * (t * a * x + b) = b * b - t * t * a * c := by
      cases hy with
      | inl h => rw [h, hs]
      | inr h => rw [h, neg_mul, mul_neg, neg_neg, hs]
    have h := complete_square ht a b c x
    rw [hsq, sub_self] at h
    cases mul_eq_zero _ _ h with
    | inl h' => exact absurd h' h4a
    | inr h' => exact h'
```

  - `hsq`：兩種情況都算出 `(2ax+b)² = b² − 4ac`；負號情況用 `(−s)(−s) = s·s`（`neg_mul`、`mul_neg`、`neg_neg`）。
  - 代入配方式，右邊變成「某數減自己」，`sub_self` 化成 `0`，得 `h : 4a · (ax²+bx+c) = 0`。
  - `mul_eq_zero` 分情況：`4a = 0` 與 `h4a` 矛盾（`absurd`），所以 `ax²+bx+c = 0`。對應紙筆第 4 步。

## 其他定理一覽

**么半群與群**

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `npow_zero`、`npow_succ` | `a⁰ = 1`、`aⁿ⁺¹ = aⁿ·a` | 按定義 `rfl` |
| `Monoid.pow_add` | `a^(m+n) = a^m · a^n` | 對 `n` 歸納，用 `omega` 調整 `m + (n+1) = m + n + 1` |
| `Monoid.npow_one` | `a¹ = a` | `show one * a = a` 後用 `one_mul` |
| `Monoid.one_unique` | 若 `e` 是左單位元，則 `e = one`（單位元唯一） | `calc e = e * one = one` |
| `Group.mul_left_cancel` | 左消去律 | 見上文 `calc` |
| `Group.mul_right_cancel` | 右消去律 `x*a = y*a ⇒ x = y` | 兩邊右乘 `inv a`，用 `mul_right_inv` |
| `Group.inv_unique` | 若 `b*a = 1`、`a*c = 1`，則 `b = c`（反元素唯一） | `calc b = b(ac) = (ba)c = c` |
| `Group.inv_inv` | `(a⁻¹)⁻¹ = a` | 套用 `inv_unique` |
| `Group.one_inv` | `one⁻¹ = one` | 由 `mul_right_inv one` 化簡 |

**環**

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `Ring.sub_eq_add_neg` | `a − b = a + (−b)` | 定義 `rfl` |
| `Ring.zero_add` | `0 + a = a` | 加法交換＋`add_zero` |
| `Ring.add_right_neg` | `a + (−a) = 0` | 加法交換＋`add_left_neg` |
| `Ring.add_left_cancel`、`add_right_cancel` | 加法消去律 | 兩邊加上 `−a` 再改寫 |
| `Ring.neg_unique` | 若 `b + a = 0`，則 `b = −a`（加法反元素唯一） | `calc` 鏈 |
| `Ring.neg_neg` | `−(−a) = a` | `neg_unique` |
| `Ring.neg_zero` | `−0 = 0` | 加法消去 |
| `Ring.zero_mul` | `0·a = 0` | 同 `mul_zero`，改用右分配律 |
| `Ring.neg_mul`、`mul_neg` | `(−a)b = −(ab)`、`a(−b) = −(ab)` | 用 `neg_unique` 證明 `(−a)b + ab = 0` |
| `Ring.neg_add` | `−(a+b) = −a + −b` | `neg_unique` 加一條 `calc` |
| `Ring.sub_zero`、`add_sub_cancel`、`sub_add_cancel`、`neg_sub`、`sub_add_sub_cancel`、`sub_sub_sub_cancel_right`、`sub_swap`、`sub_self` | 各種減法化簡：`a−0=a`、`(a+b)−b=a`、`(a−b)+b=a`、`−(a−b)=−a+b`、`(a−b)+(b−c)=a−c`、`(a−c)−(b−c)=a−b`、`a−b=−(b−a)`、`a−a=0` | 展開成 `+ −` 後 `rw` |
| `Ring.sub_eq_zero` | `a − b = 0 ⇒ a = b` | `calc` 鏈 |
| `Ring.eq_sub_of_add_eq` | `a + b = c ⇒ b = c − a`（移項） | `calc` 鏈 |
| `Ring.sq_neg` | `(−a)² = a²` | `simp only [sq, mul_neg, neg_mul, neg_neg]` |
| `Ring.sq_add` | `(a+b)² = a² + ba + (ab + b²)`（不假設交換，所以 `ab`、`ba` 分開寫） | 兩次分配律的 `calc` |
| `Ring.sq_sub` | `(a−b)²` 的類似展開 | 化成 `sq_add` |
| `Ring.mul_sub`、`sub_mul` | 乘法對減法的分配律 | 展開減法後用分配律 |
| `Ring.eq_of_eq_add_cancel`、`eq_of_add_cancel_eq` | `ring_ac_cancel` 系列巨集的輔助定理 | `rw [h, add_right_neg, add_zero]` |

**交換環**

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `CommRing.mul_left_comm`、`add_left_comm` | `a(bc) = b(ac)`、`a+(b+c) = b+(a+c)`（`ring_ac` 排序用） | 結合律＋交換律 |
| `CommRing.sub_add_distrib`、`sub_self_add`、`sub_add_right` | `a−(b+c)=(a−b)−c`、`a−(a+b)=−b`、`(a+b)−c=a+(b−c)` | `rw` |
| `CommRing.sub_mul_self` | 若 `c + c = 1`，則 `x − xc = xc`（「減去一半等於另一半」） | `eq_sub_of_add_eq` |
| `CommRing.sq_mul` | `(ax)² = a·a·x²` | `show` 展開後 `rw` 結合／交換律 |
| `CommRing.add_add_neg_add`、`add_add_right`、`add_add_left`、`pair_neg_pair`、`add_add_swap`、`add_sub_add` | 各種四項重排，例如 `(a+b)+(c+d) = (a+c)+(b+d)`、`(a+b)−(c+d) = (a−c)+(b−d)` | 一連串結合／交換律的 `rw` |
| `CommRing.npow_two` | `a^2 = sq a` | `show (1*a)*a = a*a` 後 `one_mul` |
| `CommRing.sub_sub_self` | `a − (a − b) = b` | `rw` |
| `CommRing.mul_sub_mul_add` | `(a−b)(a+b) = a² − b²`（平方差） | 分配律展開再合併 |

**域**

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `Field.inv_mul_cancel` | `a ≠ 0 ⇒ inv a · a = 1` | 交換律＋公理 |
| `Field.inv_ne_zero` | `a ≠ 0 ⇒ inv a ≠ 0` | 若 `inv a = 0` 則 `1 = a·0 = 0`，與 `zero_ne_one` 矛盾 |
| `Field.mul_left_cancel` | `a ≠ 0` 時可左消去 | 與群版同樣的 `calc` |
| `Field.mul_eq_zero` | `ab = 0 ⇒ a = 0 ∨ b = 0`（域沒有零因子） | 對 `a = 0` 用 `em`；若 `a ≠ 0` 則 `b = a⁻¹(ab) = 0` |
| `Field.sq_eq_zero` | `a² = 0 ⇒ a = 0` | `mul_eq_zero` |
| `Field.inv_inv` | `a ≠ 0 ⇒ inv (inv a) = a` | 左消去 `inv a` |
| `Field.div_eq_mul_inv`、`div_self` | `a/b = a·inv b`、`a/a = 1` | 定義 |
| `Field.div_add_distrib`、`div_mul_div_cancel`、`mul_div_mul`、`mul_div_assoc` | `(a+b)/c = a/c + b/c`、`(a/b)(b/c) = a/c`、`ab/c = (a/c)b`、`ab/c = a(b/c)` | 展開除法後 `rw` |
| `Field.div_eq_div_of_mul_eq` | 交叉相乘：`ad = cb`（`b,d ≠ 0`）⇒ `a/b = c/d` | 兩邊都寫成 `(…)·(inv b · inv d)`，用 `ring_ac` 重排 |
| `Field.inv_eq_of_mul_eq_one` | `ab = 1 ⇒ inv a = b` | 先證 `a ≠ 0`，再 `calc` |
| `Field.div_eq_inv_div` | `x/y = inv(y/x)` | `inv_eq_of_mul_eq_one` ＋ `ring_ac` |
| `Field.eq_or_eq_neg_of_mul_self_eq` | `y² = s² ⇒ y = s ∨ y = −s` | `(y−s)(y+s) = 0` 再 `mul_eq_zero`；第二種情況用 `ring_ac_cancel_left s` |
| `Field.complete_square` | 配方：`t²a(ax²+bx+c) = (tax+b)² − (b² − t²ac)` | `rw [ht]; ring_ac_cancel_left (b * b)` |
| `Field.vieta` | 兩根 `r, s` 滿足 `a(r+s) = −b`、`a·rs = c` | 用 `generalize` 把 `inv (t*a)` 換成變數 `k`，再 `ring_ac_cancel` |
| `Field.quadratic_factor` | `ax²+bx+c = a(x−r)(x−s)` | 由 `vieta` 代入，`ring_ac` 展開 |

## 本章值得注意的 Lean 寫法

- **`class … extends … where`**：定義型別類別，可繼承其他類別；欄位可以是資料（`one : G`）或命題（公理）。
- **`instance`／`scoped instance`**：提供實例；`scoped` 表示只在命名空間開啟時有效。
- **`[Monoid G]`（方括號參數）**：「實例隱式參數」，Lean 會自動搜尋實例填入。
- **`variable {G : Type} [Monoid G]`**：一次為後面所有定理加上相同參數。
- **`namespace X … end X`、`open X`**：命名空間。在 `namespace Group` 中寫 `open Monoid`，就能直接用 `one_mul` 而不必寫 `Monoid.one_mul`。
- **`attribute [simp] …`、`@[simp]`**：把定理登記為 `simp` 引理。
- **`calc`**：一步步的等式鏈，`_` 代表上一行的右邊。
- **`rw [← h]`、`rw [...] at h`**：反方向改寫；在假設裡改寫。
- **`show 新目標`**：把目標換成「按定義相等」的另一種寫法，方便後續 `rw`。例如 `npow_one` 用 `show one * a = a` 展開 `npow a 1`。
- **`.symm`**：把等式 `a = b` 翻成 `b = a`。
- **具名參數 `(a := 0)`**：例如 `add_left_cancel (a := 0) (x := -(0 : R)) (y := 0) ?_`，明確指定某個參數的值。`Ring.zero_ne_one (R := F)` 也是同樣寫法，用來指定型別參數。
- **`induction n with | zero => … | succ n ih => …`**：對自然數歸納，`ih` 是歸納假設。
- **`omega`**：自動證明自然數／整數線性算術，例如 `m + (n + 1) = m + n + 1`。
- **`constructor`** 與 **`·`**：把 `↔`（或 `∧`）拆成兩個子目標，每個用 `·` 開頭分別證明。
- **`apply h`**：用定理 `h` 的結論對上目標，剩下 `h` 的前提變成新目標。
- **`obtain ⟨hsum, hprod⟩ := vieta …`**：把一個 `∧` 的證明拆成兩部分並命名。
- **`generalize e = x at h ⊢`**：把式子 `e` 在假設 `h` 和目標（`⊢`）中全部換成新變數 `x`。`vieta` 與 `quadratic_factor` 用它把複雜的 `inv (t * a)`、`(-b + d) / (t * a)` 換成單一變數，讓 `ring_ac` 跑得動。
- **`macro "名字" : tactic => \`(tactic| …)`**：自訂 tactic 巨集；`t:term` 與 `$t` 是參數與插入。
- **`fun h => by …`**：證明 `≠`（也就是 `= → False`）時常見的寫法：先用 `fun` 拿到相等的假設，再進 tactic 模式推出矛盾。

## 小結

本章用型別類別把「群、環、域」的公理寫成類別欄位，並從最少的公理推出右反元素、消去律、`a·0 = 0`、`−(−a) = a` 等大量基本定理；`ring_ac` 巨集則提供在 `grind` 出現之前的代數自動化。最後在任意域上完整證明了二次方程求根公式與 Vieta 公式。直接 `import Minilib.Algebra` 的有第 4 章（`Order`，在 `Field` 上加入順序）、第 35 章（`GroupHom`）與第 36 章（`RingHom`）；透過第 4、5 章，全書所有用到實數運算的章節都建立在這裡的 `Field` 之上。
