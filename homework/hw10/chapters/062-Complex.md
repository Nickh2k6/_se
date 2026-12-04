# 第 62 章　Complex：複數域、共軛、模長與平方根

> 原始檔：`Minilib/Complex.lean`（約 368 行）　依賴：`Sqrt`（第 15 章）、`Polynomial`（第 39 章）、`Grind`（第 5 章）　新增公理：無

## 本章重點

本章從零建立**複數** `Complex`：把一個複數表示成一對實數 `⟨re, im⟩`（實部、虛部），定義加減乘除，並證明：

1. **複數構成一個域**（`instance : Field Complex`）——一旦證明這件事，第 3 章（`Algebra`）所有關於環與域的定理就**自動**適用於複數，不必重證。
2. 基本恆等式：`i² = −1`（`I_mul_I`）、`z·z̄ = |z|²`（`mul_conj`）、模平方與模長的乘法性（`normSq_mul`、`abs_mul`）、三角不等式（`abs_add`）、共軛保持加法與乘法。
3. **複數平方根**：`csqrt z · csqrt z = z`（`csqrt_mul_self`），進而**每個複係數二次方程都有根**（`quadratic_has_root`）。
4. **實係數多項式的複數根成對出現**：`p(z̄) = conj(p(z))`，所以 `z` 是根 ⇒ `z̄` 也是根（`eval_conj`、`conj_root`）。

本章完全沒有新公理。後面的第 64 章（`CExp`，複指數）、第 158 章（`ComplexDeriv`，複變導數）、第 166 章（`PolyEst`，多項式估計）都直接建立在這裡。

## 數學背景

### 複數就是「有序實數對」

複數 `z = a + bi`，其中 `a, b` 是實數，`i` 滿足 `i² = −1`。形式上可以把它看成平面上的點 `(a, b)`：

- 加法逐分量：`(a + bi) + (c + di) = (a + c) + (b + d)i`。
- 乘法照分配律展開並用 `i² = −1`：`(a + bi)(c + di) = (ac − bd) + (ad + bc)i`。

本章**直接用這兩條公式定義**加法和乘法，`i` 就是點 `(0, 1)`，然後**驗證** `i·i = −1`。

### 共軛、模平方、模長

- **共軛**（conjugate）：`conj(a + bi) = a − bi`，記作 `z̄`，幾何上是對實軸鏡射。
- **模平方**：`normSq z = a² + b²`。之所以先用「平方」而不直接用 `√(a² + b²)`，是因為平方是純多項式，`grind` 可以直接處理；開根號留到需要時再做。
- **模長**（absolute value / modulus）：`|z| = √(a² + b²)`，就是點到原點的距離。
- 關鍵恆等式：`z·z̄ = (a + bi)(a − bi) = a² + b²`，是一個實數。

### 除法：為什麼複數是域

**域**（field）是加減乘除（除以非零數）都能做、且滿足交換律、結合律、分配律等熟悉規則的代數結構（見第 3 章）。複數的倒數公式來自上面的恆等式：

```
1/z = z̄ / (z·z̄) = (a − bi)/(a² + b²)
```

只要 `z ≠ 0`，`a² + b² > 0`，就可以除。驗證其他公理（結合律、分配律等）只是把兩邊的實部、虛部各自展開後比較——這是一堆實數多項式恆等式，交給 `grind` 即可。

### 模長的乘法性

`|zw|² = |z|²|w|²` 展開就是著名的 **Brahmagupta–Fibonacci 恆等式**：

```
(ac − bd)² + (ad + bc)² = (a² + b²)(c² + d²)
```

（「兩個『兩平方數之和』的乘積仍是兩平方數之和」。）開根號就得 `|zw| = |z||w|`。

### 複數平方根

給 `z = a + bi`，想找 `u + vi` 使 `(u + vi)² = u² − v² + 2uvi = a + bi`。解出

```
u = √((|z| + a)/2)，  v = sign(b)·√((|z| − a)/2)
```

其中 `sign(b)` 是 `b` 的正負號（`b ≥ 0` 取 `1`，否則 `−1`）。檢查：`u² − v² = (|z| + a)/2 − (|z| − a)/2 = a`；`uv` 的絕對值是 `√((|z|² − a²)/4) = √(b²/4) = |b|/2`，所以 `2uv = sign(b)·|b| = b`。注意 `|z| ≥ |a|`，所以根號裡都非負。

有了平方根，二次公式 `x = (−b + √(b² − 4ac))/(2a)` 在複數中永遠有意義，因此**每個二次方程都有複數根**。

### 實係數多項式的根成對

若多項式 `p` 的係數都是實數，因為共軛保持加法與乘法、又不改變實數，所以 `p(z̄) = conj(p(z))`。若 `p(z) = 0`，則 `p(z̄) = conj(0) = 0`。例如 `x² + 1` 的根是 `i` 和 `−i`，正好互為共軛。

## 定義與符號

### 結構與外延性

```lean
structure Complex where
  re : Real
  im : Real
```

`structure` 定義一個「有兩個欄位的記錄型別」：`re`（實部）與 `im`（虛部）。`⟨x, y⟩` 是建構一個複數的寫法；`z.re`、`z.im` 取欄位。

```lean
theorem ext {z w : Complex} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w
  cases h1; cases h2
  rfl
```

**外延性**（extensionality）：實部、虛部分別相等 ⇒ 兩個複數相等。本章幾乎所有等式都用 `ext (實部的證明) (虛部的證明)` 來證。

### 運算

```lean
noncomputable instance : Zero Complex := ⟨⟨0, 0⟩⟩
noncomputable instance : One Complex := ⟨⟨1, 0⟩⟩
noncomputable instance : Add Complex := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
noncomputable instance : Neg Complex := ⟨fun z => ⟨-z.re, -z.im⟩⟩
noncomputable instance : Mul Complex :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
```

用 `instance` 告訴 Lean 「`Complex` 有 `0`、`1`、`+`、`−`、`*`」，之後就能寫 `z + w`、`z * w`。`noncomputable` 是因為底層的實數運算不可計算。減法不必另外定義：第 3 章的 `Ring` 已規定 `a - b = a + -b`。

接著一排 `@[simp]` 定理（`zero_re`、`add_re`、`mul_im` 等）記錄「取實部／虛部」的計算規則，例如：

```lean
@[simp] theorem mul_re (z w : Complex) : (z * w).re = z.re * w.re - z.im * w.im := rfl
```

它們都由 `rfl` 證明（照定義展開就相等），用途是讓 `simp only [mul_re, …]` 能把複數等式降成實數等式。

### 模平方與倒數

```lean
noncomputable def normSq (z : Complex) : Real := z.re * z.re + z.im * z.im

noncomputable def inv (z : Complex) : Complex :=
  ⟨z.re * Field.inv (normSq z), -z.im * Field.inv (normSq z)⟩
```

`inv z = (a − bi)/(a² + b²)`。`Field.inv` 是實數的倒數。當 `z = 0` 時 `normSq z = 0`，而本庫實數的 `inv 0` 的值不影響任何定理（域公理只要求 `a ≠ 0` 時 `a * inv a = 1`）。

### 實數嵌入、虛數單位、共軛、模長

```lean
noncomputable def ofReal (r : Real) : Complex := ⟨r, 0⟩
noncomputable def I : Complex := ⟨0, 1⟩
noncomputable def conj (z : Complex) : Complex := ⟨z.re, -z.im⟩
noncomputable def abs (z : Complex) : Real := Real.sqrt (normSq z)
```

- `ofReal r`：把實數 `r` 看成複數 `r + 0i`。
- `I`：虛數單位 `i`。
- `conj z`：共軛。
- `abs z`：模長 `√(re² + im²)`，`Real.sqrt` 是第 15 章（`Sqrt`）定義的平方根。

### 複數平方根

```lean
noncomputable def imSign (z : Complex) : Real := if 0 ≤ z.im then 1 else -1

noncomputable def csqrt (z : Complex) : Complex :=
  ⟨Real.sqrt (half (abs z + z.re)), imSign z * Real.sqrt (half (abs z - z.re))⟩
```

`imSign z` 是虛部的正負號；`half x = x * inv (1 + 1)` 是 `x/2`（第 4 章）。`csqrt` 完全照「數學背景」中的公式。這兩個定義放在 `section CSqrt` 中，並用 `attribute [local instance] Classical.propDecidable` 讓 `if 0 ≤ z.im` 能夠判斷（實數比較一般不可計算，需要古典邏輯）。

### 實係數多項式

```lean
noncomputable def realPoly (p : List Real) : Poly Complex := p.map ofReal
```

第 39 章（`Polynomial`）用係數列表 `[a₀, a₁, a₂, …]` 表示多項式 `a₀ + a₁x + a₂x² + …`（`Poly R` 就是 `List R`），求值 `Poly.eval` 用 Horner 法則遞迴定義：

```lean
def eval : Poly R → R → R
  | [], _ => 0
  | a :: p, x => a + x * eval p x
```

`realPoly p` 把實係數列表的每一項用 `ofReal` 轉成複數，得到「係數為實數的複多項式」。

## 招牌定理精講

### 定理：`instance : Field Complex`（複數是域）

- **Lean 敘述**：

```lean
noncomputable instance : Field Complex where
  add_assoc a b c := ext (by simp only [add_re]; grind) (by simp only [add_im]; grind)
  add_comm a b := ext (by simp only [add_re]; grind) (by simp only [add_im]; grind)
  add_zero a := ext (add_zero a.re) (add_zero a.im)
  add_left_neg a := ext (add_left_neg a.re) (add_left_neg a.im)
  mul_assoc a b c := ext (by simp only [mul_re, mul_im]; grind)
    (by simp only [mul_re, mul_im]; grind)
  -- …（省略：one_mul、mul_one、left_distrib、right_distrib、mul_comm 同樣模式）
  zero_ne_one h := zero_ne_one (congrArg Complex.re h)
  inv := inv
  mul_inv_cancel z hz := by
    -- …（見下文）
```

- **白話翻譯**：這不是一般的 `theorem`，而是一個**實例宣告**：「`Complex` 是一個域」。第 3 章的 `Field` 型別類別要求提供：環的十條公理（`add_assoc`、`add_comm`、`add_zero`、`add_left_neg`、`mul_assoc`、`one_mul`、`mul_one`、`left_distrib`、`right_distrib`、`zero_ne_one`）、交換律 `mul_comm`、倒數函式 `inv`，以及 `mul_inv_cancel : a ≠ 0 → a * inv a = 1`。這裡逐一給出證明。

- **證明思路**：每條公理都是「兩個複數相等」，用 `ext` 拆成實部、虛部兩個實數等式；把 `(a * b).re` 之類照定義展開後，就是實數的多項式恆等式。`0 ≠ 1` 則是因為兩者實部 `0 ≠ 1`。倒數公理需要 `a² + b² ≠ 0`。

- **Lean 證明逐段解說**：
  - `add_assoc a b c := ext (by simp only [add_re]; grind) (by simp only [add_im]; grind)`：`simp only [add_re]` 把 `(a + b + c).re` 改寫成 `a.re + b.re + c.re` 等，剩下實數的結合律交給 `grind`。
  - `add_zero a := ext (add_zero a.re) (add_zero a.im)`：更直接——實部要證 `a.re + 0 = a.re`，就是實數的 `add_zero`。這裡能直接套用，是因為 `(a + 0).re` 在定義上就等於 `a.re + 0`。
  - `zero_ne_one h := zero_ne_one (congrArg Complex.re h)`：若 `(0 : Complex) = 1`，兩邊取實部得 `(0 : Real) = 1`，與實數的 `zero_ne_one` 矛盾。
  - `inv := inv`：把型別類別要求的欄位 `inv` 設為本章定義的 `Complex.inv`。
  - 倒數公理：

```lean
  mul_inv_cancel z hz := by
    have hn := Field.mul_inv_cancel (normSq z) (normSq_ne_zero hz)
    apply ext
    · show z.re * (z.re * Field.inv (normSq z)) - z.im * (-z.im * Field.inv (normSq z)) = 1
      simp only [normSq] at hn ⊢; grind
    · show z.re * (-z.im * Field.inv (normSq z)) + z.im * (z.re * Field.inv (normSq z)) = 0
      grind
```

    `hn`：實數 `normSq z ≠ 0`（由 `normSq_ne_zero`：`z ≠ 0` ⇒ `a² + b² ≠ 0`），所以 `normSq z · (normSq z)⁻¹ = 1`。實部：`a·(a/N) − b·(−b/N) = (a² + b²)/N = 1`，展開 `normSq` 後 `grind` 用 `hn` 完成。虛部：`a·(−b/N) + b·(a/N) = 0`，純代數恆等式。

  證完之後，像 `Field.mul_left_cancel`、`Field.quadratic_eq_zero_iff` 這些第 3 章的定理都可以直接用在複數上（本章後面就用到了）。

### 定理：`Minilib.Complex.csqrt_mul_self`（以及推論 `quadratic_has_root`）

- **Lean 敘述**：

```lean
theorem csqrt_mul_self (z : Complex) : csqrt z * csqrt z = z := by
```

- **白話翻譯**：對任何複數 `z`，`csqrt z` 的平方等於 `z`。也就是每個複數都有平方根。

- **證明思路**：照「數學背景」：令 `u = √((|z| + a)/2)`、`w = √((|z| − a)/2)`、`s = sign(b)`。
  1. 先確認根號裡非負：因為 `|a| ≤ |z|`（`abs_re_le`），所以 `|z| + a ≥ 0`、`|z| − a ≥ 0`。
  2. 實部：`u² − (s·w)² = u² − w² = a`（用 `s² = 1`）。
  3. 虛部：`2·s·u·w`，其中 `u·w = √(((|z|+a)/2)·((|z|−a)/2)) = √((b/2)²) = |b|/2`，所以虛部 `= s·|b| = b`。

- **Lean 證明逐段解說**：

```lean
  have hk : (1 + 1 : Real) * Field.inv (1 + 1) = 1 :=
    Field.mul_inv_cancel _ (Ne.symm one_add_one_pos.right)
  have hk0 : (0 : Real) ≤ Field.inv (1 + 1) := le_of_lt (inv_pos one_add_one_pos)
  have hre := abs_re_le z
  have hP : 0 ≤ abs z + z.re := by grind [neg_le_abs_self z.re]
  have hM : 0 ≤ abs z - z.re := by grind [le_abs_self z.re]
  have hPh : 0 ≤ half (abs z + z.re) := mul_nonneg hP hk0
  have hMh : 0 ≤ half (abs z - z.re) := mul_nonneg hM hk0
```

準備工作（第 1 步）：`2·(1/2) = 1`、`1/2 ≥ 0`；`|a| ≤ |z|`；配合 `−a ≤ |a|` 和 `a ≤ |a|` 得 `|z| ± a ≥ 0`，除以 2 仍非負。

```lean
  apply ext
  · -- 實部：u² − w² = a
    show Real.sqrt (half (abs z + z.re)) * Real.sqrt (half (abs z + z.re))
        - imSign z * Real.sqrt (half (abs z - z.re))
          * (imSign z * Real.sqrt (half (abs z - z.re))) = z.re
    have e1 := imSign_mul_self z
    have e2 := Real.mul_self_sqrt hPh
    have e3 := Real.mul_self_sqrt hMh
    unfold half at e2 e3 ⊢; grind
```

第 2 步：`show` 把實部寫成明確的式子。`e1 : s·s = 1`，`e2 : u·u = (|z| + a)/2`，`e3 : w·w = (|z| − a)/2`（`mul_self_sqrt`：非負數的根號平方回到自己）。展開 `half` 後，`grind` 把這些等式代入化簡成 `a`。

```lean
  · -- 虛部：2·sign(b)·u·w = b
    -- …（省略 show 的式子）
    have hprod : half (abs z + z.re) * half (abs z - z.re)
        = (z.im * Field.inv (1 + 1)) * (z.im * Field.inv (1 + 1)) := by
      have hA := mul_self_abs z
      unfold half; unfold normSq at hA; grind
    have huw : Real.sqrt (half (abs z + z.re)) * Real.sqrt (half (abs z - z.re))
        = LinearOrderedField.abs z.im * Field.inv (1 + 1) := by
      rw [← Real.sqrt_mul hPh hMh, hprod, Real.sqrt_mul_self_eq_abs,
        LinearOrderedField.abs_mul, abs_of_nonneg hk0]
    grind [imSign_mul_abs z]
```

第 3 步：
- `hprod`：`((|z| + a)/2)·((|z| − a)/2) = (b/2)²`，利用 `|z|² = a² + b²`（`mul_self_abs`）由 `grind` 驗證。
- `huw`：`u·w = |b|/2`。依序改寫：`√x·√y = √(xy)`（`sqrt_mul` 反向）、代入 `hprod`、`√(t·t) = |t|`（`sqrt_mul_self_eq_abs`）、`|b·(1/2)| = |b|·|1/2| = |b|·(1/2)`。
- 最後 `grind` 配合 `imSign_mul_abs z`（`s·|b| = b`）完成：`u·(s·w) + s·w·u = 2s·(uw) = 2s·|b|/2 = b`。

**推論 `quadratic_has_root`**：

```lean
theorem quadratic_has_root {a b c : Complex} (ha : a ≠ 0) :
    ∃ x, a * x * x + b * x + c = 0 := by
  have h2 : (1 + 1 : Complex) ≠ 0 := fun h =>
    (Ne.symm one_add_one_pos.right) (congrArg Complex.re h)
  exact ⟨_, (Field.quadratic_eq_zero_iff rfl h2 ha
    (csqrt_mul_self (b * b - (1 + 1) * (1 + 1) * a * c)).symm).mpr (Or.inl rfl)⟩
```

第 3 章的 `Field.quadratic_eq_zero_iff` 在**任何域**上成立：若 `t = 1 + 1 ≠ 0`、`a ≠ 0`、且 `s` 滿足 `b² − t²ac = s²`（`s` 是判別式的平方根），則 `ax² + bx + c = 0 ⟺ x = (−b + s)/(ta) 或 x = (−b − s)/(ta)`。這裡：
- `h2`：複數 `2 ≠ 0`，因為若 `1 + 1 = 0`，取實部得實數 `1 + 1 = 0`，矛盾。
- `s` 取 `csqrt (b² − 4ac)`，`csqrt_mul_self` 正好提供 `s·s = b² − 4ac`（`.symm` 翻轉方向）。
- `.mpr (Or.inl rfl)`：用「⟸」方向，選第一個根 `x = (−b + s)/(2a)`；`⟨_, …⟩` 中的 `_` 讓 Lean 自己推出 `x` 是什麼。

這正是「證明複數是域」的回報：二次公式不必為複數重證。

### 定理：`Minilib.Complex.eval_conj`（以及推論 `conj_root`）

- **Lean 敘述**：

```lean
theorem eval_conj (p : List Real) (z : Complex) :
    Poly.eval (realPoly p) (conj z) = conj (Poly.eval (realPoly p) z) := by
```

- **白話翻譯**：`p` 是實係數列表（多項式），`z` 是任意複數。把 `z̄` 代入 `p`，等於先把 `z` 代入再取共軛：`p(z̄) = conj(p(z))`。

- **證明思路**：對係數列表歸納。空多項式 `p = 0`：`0 = conj 0`。若 `p = a + x·q(x)`（`a` 實數），則
  `p(z̄) = a + z̄·q(z̄) = a + z̄·conj(q(z)) = conj(a) + conj(z)·conj(q(z)) = conj(a + z·q(z)) = conj(p(z))`，
  用到歸納假設、共軛保加法、保乘法、實數的共軛是自己。

- **Lean 證明逐段解說**：

```lean
  induction p with
  | nil => exact conj_zero.symm
  | cons a p ih =>
    show ofReal a + conj z * Poly.eval (realPoly p) (conj z)
      = conj (ofReal a + z * Poly.eval (realPoly p) z)
    rw [ih, conj_add, conj_mul, conj_ofReal]
```

- `nil`：`eval [] _ = 0`，需要 `0 = conj 0`，即 `conj_zero` 反向。
- `cons a p ih`：列表是 `a :: p`。`show` 把 `Poly.eval` 的 Horner 定義展開（`map ofReal` 讓首項變成 `ofReal a`）。然後依序 `rw`：`ih`（把 `eval … (conj z)` 換成 `conj (eval … z)`）、`conj_add`、`conj_mul`、`conj_ofReal`，兩邊變得一模一樣。

**推論 `conj_root`**：

```lean
theorem conj_root {p : List Real} {z : Complex} (h : Poly.eval (realPoly p) z = 0) :
    Poly.eval (realPoly p) (conj z) = 0 := by
  rw [eval_conj, h, conj_zero]
```

`p(z̄) = conj(p(z)) = conj(0) = 0`，三步改寫完成。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `zero_re` ～ `mul_im`、`inv_re`、`inv_im`、`ofReal_re` 等 | 各運算取實部／虛部的公式（`@[simp]`） | `rfl` |
| `normSq_nonneg` | `|z|² ≥ 0` | 兩個平方相加非負 |
| `normSq_eq_zero`、`normSq_ne_zero` | `|z|² = 0 ⇒ z = 0`；`z ≠ 0 ⇒ |z|² ≠ 0` | 非負數相加為 0 ⇒ 各自為 0，再用 `ext` |
| `ofReal_zero`、`ofReal_one`、`ofReal_inj`、`ofReal_add`、`ofReal_neg`、`ofReal_mul` | 實數嵌入保持 0、1、加、負、乘，且是單射 | `rfl` 或 `ext` + `simp`/`grind` |
| `I_mul_I` | `i·i = −1` | `ext` 後逐分量 `grind` |
| `I_ne_zero` | `i ≠ 0` | 取虛部得 `1 = 0` 矛盾 |
| `re_add_im` | 標準形 `z = re + im·i` | `ext` + `grind` |
| `conj_conj` | `z̄̄ = z` | 虛部 `−(−b) = b` |
| `conj_add`、`conj_neg`、`conj_mul` | 共軛保持加法、負號、乘法 | `ext` + `grind` |
| `conj_ofReal`、`conj_I`、`conj_zero` | 實數的共軛是自己；`ī = −i`；`0̄ = 0` | `ext` |
| `conj_eq_self` | `z̄ = z ⇒ z` 是實數 | 虛部 `−b = b ⇒ b + b = 0 ⇒ b = 0` |
| `mul_conj` | `z·z̄ = |z|²`（作為複數） | `ext`：實部 `grind`、虛部 `−ab + ba = 0` |
| `normSq_conj`、`normSq_ofReal`、`normSq_I` | `|z̄|² = |z|²`、`|r|² = r²`、`|i|² = 1` | 展開 `normSq` 後 `grind` |
| `normSq_mul` | `|zw|² = |z|²|w|²`（Brahmagupta–Fibonacci） | 展開後 `grind` |
| `normSq_pos` | `z ≠ 0 ⇒ |z|² > 0` | 非負且不為 0 |
| `abs_nonneg`、`mul_self_abs`、`abs_eq_zero`、`abs_zero`、`abs_I` | 模長的基本性質 | 對應的 `Real.sqrt` 性質 |
| `abs_ofReal` | `|ofReal r| = |r|`（實數絕對值） | `√(r·r) = |r|` |
| `abs_conj` | `|z̄| = |z|` | `normSq_conj` |
| `abs_mul` | `|zw| = |z||w|` | `normSq_mul` + `√(xy) = √x√y` |
| `abs_add` | 三角不等式 `|z + w| ≤ |z| + |w|` | 直接套第 15 章的 Minkowski 不等式 `Real.sqrt_add_le` |
| `abs_re_le` | `|re z| ≤ |z|` | 比較平方：`a² ≤ a² + b²` |
| `imSign_mul_self` | `sign(b)² = 1` | `split` 兩種情況 |
| `imSign_mul_abs` | `sign(b)·|b| = b` | `split` 兩種情況 |
| `inv_eq_conj` | `|z| = 1 ⇒ z⁻¹ = z̄` | `z·z̄ = |z|² = 1`，再用域的左消去律 |
| `normSq_add_sub` | 平行四邊形定律 `|z+w|² + |z−w|² = 2(|z|² + |w|²)` | 展開成實數式後 `grind` |

## 本章值得注意的 Lean 寫法

- **`structure` 與匿名建構子 `⟨re, im⟩`**：`structure Complex where re : Real; im : Real` 自動產生建構子與欄位存取 `z.re`。`⟨0, 1⟩` 建出一個複數。
- **`cases z; cases w; cases h1; cases h2; rfl`**（在 `ext` 中）：`cases z` 把 `z` 拆成 `⟨re, im⟩`；對等式 `h1 : r = r'` 做 `cases` 會把 `r'` 換成 `r`（前提是其中一邊是變數）。拆完後兩邊字面相同，`rfl` 結束。
- **`instance : Field Complex where 欄位 := …`**：一次提供型別類別的所有欄位。父類別（`Ring`、`CommRing`）的欄位也直接寫在這裡；`Zero`、`One`、`Add` 等運算則由前面已宣告的實例自動補上。
- **`@[simp] theorem … := rfl`**：把定理標記為 `simp` 規則。本章常見寫法 `simp only [mul_re, add_im]; grind` 先把複數運算拆成實數，再讓 `grind` 處理實數恆等式。
- **`congrArg Complex.re h`**：從 `h : z = w` 得到 `z.re = w.re`。這是「兩個複數相等 ⇒ 實部相等」的標準寫法。
- **`show … ` 搭配 `⊢`**：`simp only [normSq] at hn ⊢` 表示同時在假設 `hn` 和目標（`⊢`）上化簡。
- **`attribute [local instance] Classical.propDecidable`**：在這個 `section` 裡，讓所有命題都「可判定」，因此 `if 0 ≤ z.im then … else …` 可以寫。`local` 表示只在這個區段有效。
- **`split` 與 `next h => …`**：`split` 把目標中的 `if … then … else …` 拆成兩個情況；`next h => …` 處理下一個子目標，並把該情況的條件命名為 `h`。
- **`grind [neg_le_abs_self z.re]`**：直接把一個已實例化的定理（不只是名稱）給 `grind` 當額外事實。
- **`unfold half at e2 e3 ⊢`**：在多個位置同時展開定義。
- **`induction p with | nil => … | cons a p ih => …`**：對列表歸納；`cons a p` 代表列表 `a :: p`，`ih` 是對 `p` 的歸納假設。

## 小結

本章以「實數對」實作複數，證明它是域，讓整個代數層的定理自動可用；再建立共軛、模平方、模長及其乘法性與三角不等式，構造出複數平方根並推出二次方程必有根，最後證明實係數多項式的複數根成對出現。下一個用到本章的是第 64 章（`CExp`），它結合第 63 章的三角函數定義複指數 `e^{iθ}`；第 158 章（`ComplexDeriv`）與第 166 章（`PolyEst`）也從這裡出發，最終通往第 176 章的代數基本定理。
