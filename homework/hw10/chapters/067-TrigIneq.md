# 第 67 章　TrigIneq：三角函數的基本不等式

> 原始檔：`Minilib/TrigIneq.lean`（約 73 行）　依賴：`Polar`（第 66 章）　新增公理：無

## 本章重點

這一章證明三個在分析裡天天用到的三角不等式：`|sin x| ≤ 1`、`|cos x| ≤ 1`；**`|sin x| ≤ |x|`**（`abs_sin_le`）；以及 **`2(1 − cos x) ≤ x²`**（`one_sub_cos_le`）。證明全部走「導數非負 ⇒ 函數遞增」這條路，所以本章先包裝了一個好用的小工具 `ge_of_deriv_nonneg`：若 `g` 的導數在 `[0, ∞)` 上非負，則 `g(0) ≤ g(x)`。這些不等式之後被用在 `exp` 不等式（第 68 章）、Riemann–Lebesgue 引理（第 142 章）、Jordan 不等式（第 143 章）、π 的估計（第 181 章）等地方。

## 數學背景

**為什麼 `|sin x| ≤ |x|`？** 幾何直覺：單位圓上角度為 `x` 的弧長是 `x`，而對應的「高度」`sin x` 是弦的一半往下投影，總是比弧短。分析的證法更乾淨：

- 令 `g(t) = t − sin t`。它的導數是 `g'(t) = 1 − cos t ≥ 0`（因為 `cos t ≤ 1`），所以 `g` 遞增。於是 `x ≥ 0` 時 `g(x) ≥ g(0) = 0`，也就是 `sin x ≤ x`。
- 同理 `h(t) = t + sin t` 的導數 `1 + cos t ≥ 0`（因為 `cos t ≥ −1`），得 `−x ≤ sin x`。
- 合起來，`x ≥ 0` 時 `−x ≤ sin x ≤ x`，即 `|sin x| ≤ x = |x|`。
- `x < 0` 時，對 `−x > 0` 用上面的結果，再利用 `sin` 是奇函數 `sin(−x) = −sin x`。

**為什麼 `2(1 − cos x) ≤ x²`？** 令 `g(t) = t² − 2 + 2cos t`，則 `g(0) = 0`，`g'(t) = 2t − 2 sin t = 2(t − sin t)`。剛剛已證 `t ≥ 0` 時 `sin t ≤ t`，所以 `g' ≥ 0`，`g` 遞增，`g(x) ≥ 0`，整理得 `2 − 2cos x ≤ x²`。負的 `x` 再用 `cos` 是偶函數。這個不等式等價於 `1 − cos x ≤ x²/2`，是 `cos x ≈ 1 − x²/2`（Taylor 展開）的「單邊」嚴格版本。

這裡的關鍵工具是**單調性定理**：導數處處非負的函數是遞增的。它是均值定理（mean value theorem）的推論，而均值定理依賴實數的**完備性**（completeness，「有上界的集合一定有最小上界」），所以原始檔開頭特別註明「用到完備性」。

## 定義與符號

本章沒有新定義。沿用：

- `sin`、`cos`、`deriv_sin`、`deriv_cos`、`sin_sq_add_cos_sq`（第 63 章 `Trig`）。
- `cos_neg_sin_neg`（第 66 章 `Polar`）：`cos(−x) = cos x ∧ sin(−x) = −sin x`。
- `LinearOrderedField.abs`（第 4 章 `Order`）：絕對值，定義為 `if 0 ≤ x then x else -x`。因為本庫也有複數的 `Complex.abs`，這裡寫全名避免混淆。
- `HasDerivAt f a d`（第 13 章 `Limits`）：「`f` 在點 `a` 的導數是 `d`」。

## 招牌定理精講

### 定理：`Minilib.Trig.ge_of_deriv_nonneg`

這是本章的「引擎」，其他三個不等式都靠它。

- **Lean 敘述**：

```lean
theorem ge_of_deriv_nonneg {g g' : Real → Real} (hd : ∀ t, HasDerivAt g t (g' t)) (hp : ∀ t, 0 ≤ t → 0 ≤ g' t)
    {x : Real} (hx : 0 ≤ x) : g 0 ≤ g x :=
```

- **白話翻譯**：`g` 是一個實函數，`g'` 是它的導函數。`hd`：在每一點 `t`，`g` 的導數都是 `g' t`（`g` 處處可微）。`hp`：只要 `t ≥ 0`，`g' t ≥ 0`。`hx`：`x ≥ 0`。結論：`g(0) ≤ g(x)`。一句話：**在 `[0, ∞)` 上導數非負的函數，在 `x ≥ 0` 的值不小於 `g(0)`**。

- **證明思路**：直接套用第 14 章的 `monotone_of_deriv_nonneg`（在區間 `[a, b]` 上連續、內部可微且導數 ≥ 0 ⇒ 在 `[a, b]` 上遞增），取區間為 `[0, x]`，比較 `0` 與 `x` 兩點。

- **Lean 證明逐段解說**：

```lean
  monotone_of_deriv_nonneg (fun t _ _ => continuousAt_of_deriv (hd t)) (fun t _ _ => hd t)
    (fun t h1 _ => hp t (le_of_lt h1)) 0 x (le_refl 0) hx (le_refl x)
```

這是一個「項模式」（term-mode）證明，沒有 `by`，直接寫出證明物件。`monotone_of_deriv_nonneg` 需要三個前提：
1. 連續：`fun t _ _ => continuousAt_of_deriv (hd t)`——可微就連續。兩個底線 `_` 是「`0 ≤ t`、`t ≤ x`」這兩個用不到的假設。
2. 可微：`fun t _ _ => hd t`。
3. 導數非負：在開區間內 `0 < t`（叫 `h1`），用 `le_of_lt h1` 降成 `0 ≤ t` 再餵給 `hp`。

之後它給出「對所有 `x₁ ≤ y₁` 在區間內，`g x₁ ≤ g y₁`」，我們代入 `x₁ = 0`、`y₁ = x`，並提供 `0 ≤ 0`、`0 ≤ x`、`x ≤ x` 三個區間條件。

### 定理：`Minilib.Trig.abs_sin_le`

- **Lean 敘述**：

```lean
theorem abs_sin_le (x : Real) : LinearOrderedField.abs (sin x) ≤ LinearOrderedField.abs x := by
```

- **白話翻譯**：對任意實數 `x`，`|sin x| ≤ |x|`。

- **證明思路**：先證輔助定理 `sin_bounds`：`x ≥ 0` ⇒ `−x ≤ sin x ≤ x`（用 `ge_of_deriv_nonneg` 分別作用在 `t + sin t` 與 `t − sin t`）。再分 `x ≥ 0`、`x ≤ 0` 兩種情況。

- **Lean 證明逐段解說**：先看輔助定理 `sin_bounds` 的上界部分：

```lean
  · have := ge_of_deriv_nonneg (g := fun t => t - sin t) (g' := fun t => 1 - cos t)
      (fun t => deriv_sub (deriv_id t) (deriv_sin t)) (fun t _ => by have := cos_le_one t; grind) hx
    simp only [sin_zero] at this; grind
```

用具名參數指定 `g(t) = t − sin t`、`g'(t) = 1 − cos t`。導數由「差的導數」`deriv_sub` 組合出來：`deriv_id t` 說 `t ↦ t` 的導數是 1，`deriv_sin t` 說 `sin` 的導數是 `cos t`。非負性用 `cos_le_one`。結果 `this : 0 - sin 0 ≤ x - sin x`，`simp only [sin_zero]` 把 `sin 0` 換成 0，`grind` 整理成 `sin x ≤ x`。下界部分完全對稱，換成 `t + sin t` 與 `neg_one_le_cos`。

接著主定理：

```lean
  rcases le_total 0 x with h | h
  · have := sin_bounds h; grind [LinearOrderedField.abs]
  · have := sin_bounds (x := -x) (by grind)
    rw [(cos_neg_sin_neg x).2] at this; grind [LinearOrderedField.abs]
```

`le_total 0 x` 給出 `0 ≤ x ∨ x ≤ 0`，`rcases … with h | h` 分兩支。
- `x ≥ 0`：拿到 `−x ≤ sin x ≤ x`，`grind [LinearOrderedField.abs]` 把絕對值的定義（`if … then … else …`）展開，自動做分情況討論。
- `x ≤ 0`：對 `−x` 用 `sin_bounds`，得到 `x ≤ sin(−x) ≤ −x`；用 `(cos_neg_sin_neg x).2`（`sin(−x) = −sin x`）改寫，再交給 `grind`。

### 定理：`Minilib.Trig.one_sub_cos_le`

- **Lean 敘述**：

```lean
theorem one_sub_cos_le (x : Real) : (1 - cos x) + (1 - cos x) ≤ x * x := by
```

- **白話翻譯**：對任意實數 `x`，`2(1 − cos x) ≤ x²`。（本庫習慣把 `2a` 寫成 `a + a`、`x²` 寫成 `x * x`，這樣 `grind` 比較好處理。）

- **證明思路**：先對 `y ≥ 0` 證明（用 `g(t) = t² − 2 + 2cos t`，導數 `2t − 2sin t ≥ 0`），再用 `cos` 的偶性推到 `y < 0`。

- **Lean 證明逐段解說**：

```lean
  have key : ∀ y : Real, 0 ≤ y → (1 - cos y) + (1 - cos y) ≤ y * y := fun y hy => by
    have := ge_of_deriv_nonneg (g := fun t => t * t - (1 + 1) + (cos t + cos t))
      (g' := fun t => (t + t) - (sin t + sin t))
      (fun t => deriv_eq_of (deriv_add (deriv_sub (deriv_mul (deriv_id t) (deriv_id t)) (deriv_const _ t))
        (deriv_add (deriv_cos t) (deriv_cos t))) (by grind))
      (fun t ht => by have := (sin_bounds ht).2; grind) hy
    simp only [cos_zero] at this; grind
```

先證非負版本 `key`。導數的計算是一層層組合出來的：`deriv_mul (deriv_id t) (deriv_id t)` 算 `t · t` 的導數（乘積法則，得 `1·t + t·1`），`deriv_const` 算常數 2 的導數 0，`deriv_cos` 算 `cos` 的導數 `−sin t`，再用 `deriv_add`、`deriv_sub` 組起來。組出來的導數式子長得和我們寫的 `g'` 不完全一樣（例如 `1*t + t*1 - 0 + (-sin t + -sin t)`），所以外面包一層 `deriv_eq_of … (by grind)`：「導數是 `d`，而 `d = d'`，所以導數也是 `d'`」，`grind` 負責證明兩個式子相等。導數非負用 `sin_bounds` 的上界 `sin t ≤ t`。

```lean
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by grind); rw [(cos_neg_sin_neg x).1] at this; grind
```

`x ≥ 0` 直接用 `key`；`x ≤ 0` 時對 `−x` 用 `key`，再把 `cos(−x)` 換成 `cos x`，`(-x) * (-x) = x * x` 由 `grind` 處理。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `abs_sin_le_one`、`abs_cos_le_one` | `|sin x| ≤ 1`、`|cos x| ≤ 1` | 用 `le_of_mul_self_le` 化成 `|sin x|² ≤ 1`，`|a|·|a| = |a·a| = a·a`，再由 `sin² + cos² = 1` 與 `cos² ≥ 0` 用 `grind` |
| `cos_le_one` | `cos x ≤ 1` | `cos x ≤ |cos x| ≤ 1`，用 `le_trans` 串起來 |
| `neg_one_le_cos` | `−1 ≤ cos x` | `−|cos x| ≤ cos x` 加上 `|cos x| ≤ 1`，`grind` |
| `sin_bounds` | `x ≥ 0` ⇒ `−x ≤ sin x ∧ sin x ≤ x` | 對 `t + sin t` 與 `t − sin t` 各用一次 `ge_of_deriv_nonneg`（見上） |

## 本章值得注意的 Lean 寫法

- **項模式證明**：`ge_of_deriv_nonneg` 的 `:=` 後面沒有 `by`，直接寫出一個函式呼叫當作證明。命題即型別、證明即程式（見第 1 章），所以「呼叫一個定理並把前提一個個塞進去」本身就是證明。
- **`fun t _ _ => …`**：用匿名函式提供「對所有 `t`，若 … 且 … 則 …」形式的前提；用不到的假設用 `_` 略過。
- **`rcases le_total 0 x with h | h`**：把「或」拆成兩個分支，每支各有一個名叫 `h` 的假設（型別不同）。
- **導數的「組合式」計算**：`deriv_add`、`deriv_sub`、`deriv_mul`、`deriv_id`、`deriv_const` 像積木一樣把複雜函式的導數拼出來，這是本庫沒有 `simp` 自動求導時的標準寫法。
- **`deriv_eq_of h (by grind)`**：導數算出來的形式和想要的形式只差代數整理時，用這招「換個寫法」。它的定義就是 `e ▸ h`（用等式 `e` 改寫 `h`）。
- **`grind [LinearOrderedField.abs]`**：把 `abs` 加進 `grind` 的展開清單，讓它自動拆開 `if … then … else …` 討論正負號。
- **`simp only [sin_zero] at this`**：只用指定的改寫規則化簡某個假設，比 `simp` 可控。

## 小結

本章以「導數非負 ⇒ 遞增」為唯一工具，得到 `|sin x| ≤ 1`、`|sin x| ≤ |x|`、`2(1 − cos x) ≤ x²` 等基本不等式。`import Minilib.TrigIneq` 的模組有第 68 章（`ExpIneq`）、第 142 章（`RiemannLebesgue`）、第 143 章（`Jordan`）、第 146 章（`WallisPrep`）、第 167 章（`CExpDeriv`）、第 181 章（`PiBounds`）；其中 `ge_of_deriv_nonneg` 這個「從 0 往右比大小」的模板會在下一章證明 `exp` 不等式時再度登場。
