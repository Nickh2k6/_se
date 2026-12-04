# 第 130 章　Substitution：定積分的變數變換與幾個具體積分

> 原始檔：`Minilib/Substitution.lean`（約 79 行）　依賴：`FTC`（第 72 章）、`Pi`（第 65 章）　新增公理：無

## 本章重點

這一章證明了微積分課本裡的**變數變換公式**（也就是俗稱的「u 代換」）：

- `integral_comp_mul_deriv`：如果 `F' = f`，那麼 `∫ₐᵇ f(g(x))·g'(x) dx = F(g(b)) − F(g(a))`。
- `integral_subst`：再多加「`f` 連續」與「`g(a) ≤ g(b)`」，就得到標準形式 `∫ₐᵇ f(g(x))·g'(x) dx = ∫_{g(a)}^{g(b)} f(u) du`。

此外還算出了四個具體的積分：`∫₀^π sin = 2`、`∫₀^{π/2} cos = 1`、`∫₀^{2π} sin = 0`，以及示範用的 `∫₀ˣ 2t·e^{t²} dt = e^{x²} − 1`。
這些結果全部建立在第 72 章（`FTC`）的微積分基本定理 `ftc2` 上，本章沒有新增任何公理。後面的 `SinSqIntegral`（第 137 章）與 `PlaneCurve`（第 151 章）都會用到本章。

## 數學背景

### 變數變換在做什麼？

高中／大一學過的「u 代換」：要算 `∫ 2t·e^{t²} dt`，令 `u = t²`，則 `du = 2t dt`，積分變成 `∫ eᵘ du = eᵘ`，再把 `u = t²` 代回去。

它背後其實只是**鏈式法則（chain rule，合成函數的微分規則）倒過來用**：

- 鏈式法則說：`(F(g(x)))' = F'(g(x)) · g'(x)`。
- 如果 `F' = f`，那 `F(g(x))` 就是 `f(g(x))·g'(x)` 的一個反導數（antiderivative，導數等於它的函數）。
- 再套微積分基本定理第二部分（`∫ₐᵇ h = H(b) − H(a)`，其中 `H' = h`），就得到

  `∫ₐᵇ f(g(x))·g'(x) dx = F(g(b)) − F(g(a))`。

- 而右邊 `F(g(b)) − F(g(a))`，再用一次微積分基本定理，正好就是 `∫_{g(a)}^{g(b)} f(u) du`。

這就是變數變換公式。整個證明只有「鏈式法則＋兩次微積分基本定理」。

### 為什麼要 `g(a) ≤ g(b)`？

本庫的積分 `integral f a b`（第 57 章）是用「等分 Riemann 和的極限」定義的，而 `ftc2` 只在 `a ≤ b` 的情況下證明。所以要把 `F(g b) − F(g a)` 寫回成 `∫_{g a}^{g b} f`，需要上下限 `g a ≤ g b` 的順序。

### 三角函數的積分

`-cos` 的導數是 `sin`，所以 `∫₀^π sin = (−cos π) − (−cos 0) = 1 + 1 = 2`。同理 `∫₀^{2π} sin = −cos(2π) + cos 0 = −1 + 1 = 0`；`sin` 的導數是 `cos`，所以 `∫₀^{π/2} cos = sin(π/2) − sin 0 = 1`。
注意：本庫中 `π/2` 是以 `halfPi`（`cos` 的第一個正零點）定義的，`pi` 定義為 `halfPi + halfPi`（見第 65 章）。

## 定義與符號

本章沒有新定義，沿用以下前面章節的概念：

- `integral f a b`：`∫ₐᵇ f`，第 57 章（`Integral`）以等分 Riemann 和的極限定義。
- `HasDerivAt f a f'`：「`f` 在 `a` 的導數是 `f'`」，第 13 章（`Limits`）以差商的 ε-δ 極限定義。
- `ContinuousOn f a b`：`f` 在閉區間 `[a, b]` 上每一點都連續（第 13 章）。
- `ContinuousAt f t`：`f` 在點 `t` 連續。
- `ftc2`：微積分基本定理第二部分（第 72 章），敘述為

```lean
theorem ftc2 {F f : Real → Real} {a b : Real} (hab : a ≤ b) (hF : ContinuousOn F a b)
    (hd : ∀ t, a < t → t < b → HasDerivAt F t (f t)) (hf : ContinuousOn f a b) :
    integral f a b = F b - F a := by
```

也就是：`F` 在 `[a,b]` 連續、在 `(a,b)` 內導數是 `f`、`f` 在 `[a,b]` 連續 ⇒ `∫ₐᵇ f = F(b) − F(a)`。

## 招牌定理精講

### 定理：`Minilib.FTC.integral_comp_mul_deriv`

- **Lean 敘述**：

```lean
theorem integral_comp_mul_deriv {F f g g' : Real → Real} {a b : Real} (hab : a ≤ b)
    (hF : ∀ t, HasDerivAt F t (f t)) (hg : ∀ x, HasDerivAt g x (g' x))
    (hc : ContinuousOn (fun x => f (g x) * g' x) a b) :
    integral (fun x => f (g x) * g' x) a b = F (g b) - F (g a) := by
```

- **白話翻譯**：
  - `F f g g'`：四個實函數；`a b`：積分上下限。
  - `hab : a ≤ b`：下限不超過上限。
  - `hF`：在**每一個**實數 `t`，`F` 的導數是 `f(t)`（`F` 是 `f` 的反導數）。
  - `hg`：在每一個 `x`，`g` 的導數是 `g'(x)`。
  - `hc`：被積函數 `x ↦ f(g(x))·g'(x)` 在 `[a, b]` 上連續（`ftc2` 需要這個）。
  - 結論：`∫ₐᵇ f(g(x))·g'(x) dx = F(g(b)) − F(g(a))`。
- **證明思路**：
  1. 用鏈式法則：`x ↦ F(g(x))` 的導數是 `f(g(x))·g'(x)`。
  2. 可微 ⇒ 連續，所以 `F ∘ g` 在 `[a,b]` 上連續。
  3. 套 `ftc2`，取反導數為 `F ∘ g`，得到 `∫ₐᵇ … = F(g b) − F(g a)`。
- **Lean 證明逐段解說**：

```lean
  have hd : ∀ x, HasDerivAt (fun x => F (g x)) x (f (g x) * g' x) := fun x =>
    deriv_comp (g := F) (hg x) (hF (g x))
```

第 1 步：`deriv_comp` 是第 13 章的鏈式法則，敘述為「`f` 在 `a` 導數 `f'`、`g` 在 `f a` 導數 `g'` ⇒ `x ↦ g (f x)` 在 `a` 的導數是 `g' * f'`」。這裡把它的 `g` 指定成我們的 `F`（`(g := F)` 是「具名引數」寫法，指定隱式參數的值），把 `hg x`（`g` 在 `x` 的導數）和 `hF (g x)`（`F` 在 `g x` 的導數是 `f (g x)`）餵進去，就得到 `F ∘ g` 的導數 `f (g x) * g' x`。

```lean
  exact ftc2 (F := fun x => F (g x)) hab (fun x _ _ => continuousAt_of_deriv (hd x))
    (fun x _ _ => hd x) hc
```

第 2、3 步：直接套 `ftc2`，反導數指定為 `fun x => F (g x)`。
  - 連續性那一格：`fun x _ _ => continuousAt_of_deriv (hd x)`——對每個 `x`（兩個底線 `_ _` 是 `a ≤ x`、`x ≤ b` 兩個用不到的前提），用「可微 ⇒ 連續」得到連續。
  - 導數那一格：`fun x _ _ => hd x`，同樣忽略 `a < x`、`x < b` 兩個前提。
  - 被積函數連續：就是假設 `hc`。

`ftc2` 的結論 `integral … = (fun x => F (g x)) b - (fun x => F (g x)) a` 與目標在定義上相同（只差 β-化簡，也就是把 `(fun x => …) b` 代入展開），所以 `exact` 直接接受。

### 定理：`Minilib.FTC.integral_subst`

- **Lean 敘述**：

```lean
theorem integral_subst {F f g g' : Real → Real} {a b : Real} (hab : a ≤ b) (hgab : g a ≤ g b)
    (hF : ∀ t, HasDerivAt F t (f t)) (hf : ∀ t, ContinuousAt f t) (hg : ∀ x, HasDerivAt g x (g' x))
    (hc : ContinuousOn (fun x => f (g x) * g' x) a b) :
    integral (fun x => f (g x) * g' x) a b = integral f (g a) (g b) := by
```

- **白話翻譯**：比上一個定理多兩個前提：
  - `hgab : g a ≤ g b`：換元後的上下限順序正確；
  - `hf`：`f` 處處連續（讓右邊的積分 `∫_{g a}^{g b} f` 可以用 `ftc2` 計算）。
  - 結論：`∫ₐᵇ f(g(x))·g'(x) dx = ∫_{g(a)}^{g(b)} f(u) du`——課本上的變數變換公式。
- **證明思路**：左邊用上一個定理化成 `F(g b) − F(g a)`；右邊用 `ftc2`（反導數 `F`）也化成 `F(g b) − F(g a)`。兩邊相等。
- **Lean 證明逐段解說**：

```lean
  rw [integral_comp_mul_deriv hab hF hg hc,
    ftc2 hgab (fun t _ _ => continuousAt_of_deriv (hF t)) (fun t _ _ => hF t) (fun t _ _ => hf t)]
```

只有一個 `rw`（改寫），連續做兩次改寫：
  1. 用 `integral_comp_mul_deriv` 把左邊換成 `F (g b) - F (g a)`；
  2. 用 `ftc2`（區間 `[g a, g b]`，`F` 連續因為可微、導數是 `f`、`f` 連續）把右邊 `integral f (g a) (g b)` 也換成 `F (g b) - F (g a)`。
  兩邊變成一模一樣，`rw` 結束時會自動用 `rfl` 關閉目標。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `deriv_neg_cos` | `-cos` 的導數是 `sin` | `deriv_neg (deriv_cos t)` 得到 `-(-sin t)`，再用 `deriv_eq_of` 與 `grind` 化簡成 `sin t` |
| `integral_sin_pi` | `∫₀^π sin = 2` | `ftc2` 取反導數 `-cos`，再代入 `cos π = −1`、`cos 0 = 1` |
| `integral_cos_halfPi` | `∫₀^{π/2} cos = 1` | `ftc2` 取反導數 `sin`，代入 `sin(π/2) = 1`、`sin 0 = 0` |
| `integral_sin_two_pi` | `∫₀^{2π} sin = 0`（`2π` 寫作 `pi + pi`） | `ftc2` 取反導數 `-cos`，代入 `cos(2π) = 1`、`cos 0 = 1` |
| `integral_two_mul_exp_sq` | `x ≥ 0` 時 `∫₀ˣ e^{t²}·(t+t) dt = e^{x²} − 1` | 套 `integral_comp_mul_deriv`，`F = exp`、`g(t) = t·t`，最後用 `exp 0 = 1` |

`integral_two_mul_exp_sq` 的證明值得一看：

```lean
theorem integral_two_mul_exp_sq {x : Real} (hx : 0 ≤ x) :
    integral (fun t => exp (t * t) * (t + t)) 0 x = exp (x * x) - 1 := by
  have hg : ∀ t : Real, HasDerivAt (fun t => t * t) t (t + t) := fun t =>
    deriv_eq_of (deriv_mul (deriv_id t) (deriv_id t)) (by grind)
  rw [integral_comp_mul_deriv (F := exp) (g := fun t => t * t) hx deriv_exp hg
    -- …（省略：被積函數連續性的證明）
  show exp (x * x) - exp (0 * 0) = _
  rw [show (0 : Real) * 0 = 0 by grind, exp_zero]
```

- 先證 `t ↦ t·t` 的導數是 `t + t`：乘法法則 `deriv_mul` 給出 `1·t + t·1` 之類的式子，再用 `deriv_eq_of … (by grind)` 把它改寫成 `t + t`。
- 然後套變數變換定理，`F` 取 `exp`（`deriv_exp` 說 `exp` 的導數是自己），`g` 取 `t ↦ t·t`。
- 最後目標變成 `exp (x * x) - exp (0 * 0) = exp (x * x) - 1`，把 `0 * 0` 換成 `0`、`exp 0` 換成 `1` 即可。

注意本庫用 `t + t` 而不是 `2 * t`，用 `t * t` 而不是 `t^2`，這是為了讓 `grind` 等自動化工具處理起來更直接。

## 本章值得注意的 Lean 寫法

- **具名引數 `(F := …)`、`(g := F)`**：當定理的某些參數是隱式的（寫在 `{}` 裡），Lean 通常自己推斷；但推斷不出來或想明確指定時，可以用 `(名稱 := 值)` 指定。例如 `deriv_comp (g := F) …` 把 `deriv_comp` 裡名為 `g` 的隱式參數設成我們的 `F`。
- **`fun x _ _ => …`**：`ContinuousOn` 與 `ftc2` 的導數前提都是「`∀ x, a ≤ x → x ≤ b → …`」的形式。用 `fun x _ _ => …` 建構證明時，兩個底線代表「這兩個前提我收下了但用不到」。
- **`show … `**：把目標改寫成「定義上相等」的另一種寫法，方便後面的 `rw` 找到要改寫的式子。例如 `show -cos pi - -cos 0 = 2` 把 `(fun x => -cos x) pi - (fun x => -cos x) 0` 展開。
- **`rw [A, B]` 自動關閉目標**：改寫後若兩邊完全一樣，`rw` 會自動以 `rfl` 結束證明（見第 1 章）。
- **`deriv_eq_of h (by grind)`**：導數算出來的式子常常「數值上對但長得不一樣」，這個小引理讓你先得到 `HasDerivAt f a d`，再證 `d = d'` 換成想要的形式。

## 小結

本章用「鏈式法則＋微積分基本定理」證明了變數變換公式，並順便算出 `sin`、`cos` 在 `[0, π]`、`[0, π/2]`、`[0, 2π]` 上的積分。這些具體值與 `deriv_neg_cos` 會在第 137 章（`SinSqIntegral`）計算 `∫ sin²` 時用到；變數變換公式則會在第 151 章（`PlaneCurve`）處理曲線時用到。
