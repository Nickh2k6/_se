# 第 133 章　Green：矩形上的 Green 定理

> 原始檔：`Minilib/Green.lean`（約 107 行）　依賴：`Fubini`（第 132 章）、`FTC`（第 72 章）　新增公理：無

## 本章重點

本章證明**矩形上的 Green 定理**（`green_rect`）：若 `P(x, y)`、`Q(x, y)` 在矩形 `[a, b] × [c, d]` 上有偏導數 `P_y`、`Qₓ`，且這兩個偏導數在矩形上一致連續，則

`∬ (Qₓ − P_y) dA = ∫_cᵈ (Q(b, y) − Q(a, y)) dy − ∫ₐᵇ (P(x, d) − P(x, c)) dx`。

右邊正是沿矩形邊界逆時針走一圈的線積分 `∮ P dx + Q dy`（把對邊兩兩分組）。證明只用到兩個工具：上一章的 **Fubini 定理**，以及**微積分基本定理**。為此本章先補上「一致連續模版本」的幾個積分工具：`ftc2'`、`integral_sub'`、`integral_congr`。最後用 `green_area` 示範：取 `Q = x`、`P = 0` 就得到矩形面積 `(b − a)(d − c)`。後面的第 134 章（`Leibniz`，會用到 `integral_congr`）與第 159 章（`CauchyRect`，複變的 Cauchy 定理矩形版）會用到本章。

## 數學背景

### Green 定理是什麼？

Green 定理（格林定理）是平面上的「微積分基本定理」：**區域內部某種導數的積分，等於邊界上的積分**。對一維的微積分基本定理，`∫ₐᵇ F' = F(b) − F(a)`，「邊界」就是兩個端點；Green 定理把這件事推廣到平面區域，「邊界」變成一條封閉曲線。

一般形式為 `∬_D (∂Q/∂x − ∂P/∂y) dA = ∮_{∂D} P dx + Q dy`。

- `∂Q/∂x`（偏導數，partial derivative）：把 `y` 固定，只對 `x` 微分。本章記為 `Qₓ`。
- `∮_{∂D}`：沿區域 `D` 的邊界逆時針走一圈的線積分。

### 為什麼矩形版本很好證？

在矩形 `[a, b] × [c, d]` 上，可以把兩項分開處理：

- **`∬ Qₓ`**：用 Fubini 先對 `x` 積分。固定 `y`，`∫ₐᵇ Qₓ(x, y) dx = Q(b, y) − Q(a, y)`（微積分基本定理）。再對 `y` 積分，得到 `∫_cᵈ (Q(b, y) − Q(a, y)) dy`，這是右邊界減左邊界。
- **`∬ P_y`**：本來就是先對 `y` 積分。固定 `x`，`∫_cᵈ P_y(x, y) dy = P(x, d) − P(x, c)`。再對 `x` 積分得 `∫ₐᵇ (P(x, d) − P(x, c)) dx`，這是上邊界減下邊界。

兩者相減就是定理。

和逆時針線積分的對應：下邊（`y = c`，向右走）貢獻 `∫ₐᵇ P(x, c) dx`；上邊（`y = d`，向左走）貢獻 `−∫ₐᵇ P(x, d) dx`；右邊（`x = b`，向上走）貢獻 `∫_cᵈ Q(b, y) dy`；左邊（`x = a`，向下走）貢獻 `−∫_cᵈ Q(a, y) dy`。加起來正是定理右邊。

### 範例：用 Green 定理算面積

取 `Q(x, y) = x`、`P = 0`，則 `Qₓ = 1`、`P_y = 0`，左邊是 `∬ 1 = 矩形面積`；右邊是 `∫_cᵈ (b − a) dy − 0 = (b − a)(d − c)`。

## 定義與符號

本章沒有新的 `def`，沿用：

- `UnifOn f a b`、`UnifOn2 f a b c d`：第 132 章的一致連續模（區間版、矩形版）。
- `R f a b n`：等分 Riemann 和；`R_eq_sum`、`R_tendsTo'`、`unif_pt_mem` 等工具都來自第 132 章。
- 偏導數不另外定義，而是用 `HasDerivAt (fun s => Q s y) x (Qx x y)` 表示「固定 `y`，`s ↦ Q(s, y)` 在 `x` 的導數是 `Qx x y`」。

## 招牌定理精講

### 定理：`Minilib.Integral.ftc2'`（一致連續模版本的微積分基本定理）

- **Lean 敘述**：

```lean
theorem ftc2' {F f : Real → Real} {a b : Real} (hab : a ≤ b) (hF : ContinuousOn F a b)
    (hd : ∀ t, a < t → t < b → HasDerivAt F t (f t)) (hu : UnifOn f a b) :
    integral f a b = F b - F a := by
```

- **白話翻譯**：和第 72 章的 `ftc2` 幾乎一樣：`F` 在 `[a, b]` 連續、在 `(a, b)` 內導數是 `f`，結論 `∫ₐᵇ f = F(b) − F(a)`。差別只在最後一個前提：`ftc2` 要求 `ContinuousOn f a b`，這裡改成 `f` 在 `[a, b]` 上**有一致連續模**（`UnifOn f a b`）。後者只看 `[a, b]` 內的值，適用於「只在矩形上有好性質」的偏導數。
- **證明思路**：和 `ftc2` 相同。給定 `ε`，取一致連續模 `δ`；對每個步長 `< δ` 的等分，沿分割每一小段用均值定理，得到 `|F(b) − F(a) − Riemann 和| ≤ ε(b − a)`（第 72 章的 `rsum_mvt`）。讓分割數趨於無窮，Riemann 和趨於積分，所以 `|F(b) − F(a) − ∫f| ≤ ε(b − a)` 對所有 `ε > 0` 成立，因此相等。
- **Lean 證明逐段解說**：

```lean
  have key := eq_zero_of_abs_le (sub_nonneg hab) (fun ε hε => by
    obtain ⟨δ, hδ, hmod⟩ := hu ε hε
    obtain ⟨N, hN⟩ := step_small a b hδ
    have hlim := seq_add (seq_const (F b - F a)) (seq_neg (seq_shift' N (R_tendsTo' hab hu)))
    refine abs_le_of_tendsTo hlim (fun n => ?_)
```

  - `eq_zero_of_abs_le`（第 57 章）：要證 `x = 0`，只要對每個 `ε > 0` 證 `|x| ≤ ε·K`（這裡 `K = b − a ≥ 0`）。
  - 從 `hu` 取出模 `δ`，從 `step_small` 取出 `N`，使第 `N` 項以後的步長都 `< δ`。
  - `hlim`：數列 `n ↦ (F b − F a) − R f a b (n + N)` 收斂到 `(F b − F a) − ∫f`。這裡用的是第 132 章的 `R_tendsTo'`（一致連續模版本的「Riemann 和收斂到積分」）。
  - `abs_le_of_tendsTo`：只要數列每項的絕對值 `≤ ε(b − a)`，極限也是。

```lean
    have h := rsum_mvt hF hd hmod a (unif a b (n + N)) (unif_sorted' hab _)
      (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN _ (Nat.le_add_left N n))) a _)
      (unif_bounds hab _)
    rw [unif_last] at h
    exact h)
  grind
```

  - `rsum_mvt`（第 72 章）：沿著一個每段 `< δ` 的分割累加均值定理，得 `|F(終點) − F(起點) − Riemann 和| ≤ ε·(終點 − 起點)`。給它分割的排序性、細度、以及所有分點都在 `[a, b]` 內（`unif_bounds`）。
  - `rw [unif_last] at h`：等分的終點 `lastPt a (unif a b _)` 就是 `b`。
  - 外面的 `grind`：由 `key : F b - F a - integral f a b = 0` 推出目標 `integral f a b = F b - F a`。

### 定理：`Minilib.Integral.green_rect`

- **Lean 敘述**：

```lean
theorem green_rect {P Q Py Qx : Real → Real → Real} {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hQ : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun s => Q s y) x (Qx x y))
    (hP : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun t => P x t) y (Py x y))
    (hQx : UnifOn2 Qx a b c d) (hPy : UnifOn2 Py a b c d) :
    integral (fun x => integral (fun y => Qx x y - Py x y) c d) a b
      = integral (fun y => Q b y - Q a y) c d - integral (fun x => P x d - P x c) a b := by
```

- **白話翻譯**：
  - `P Q Py Qx`：四個二元函數，`Py`、`Qx` 扮演偏導數 `∂P/∂y`、`∂Q/∂x` 的角色。
  - `hQ`：對矩形（**含邊界**）中每一點 `(x, y)`，固定 `y` 時 `s ↦ Q(s, y)` 在 `x` 的導數是 `Qx(x, y)`。
  - `hP`：同理，固定 `x` 時 `t ↦ P(x, t)` 在 `y` 的導數是 `Py(x, y)`。
  - `hQx`、`hPy`：兩個偏導數在矩形上一致連續。
  - 結論：`∫ₐᵇ ∫_cᵈ (Qₓ − P_y) dy dx = ∫_cᵈ (Q(b, y) − Q(a, y)) dy − ∫ₐᵇ (P(x, d) − P(x, c)) dx`。
  - 註：本庫的 `HasDerivAt` 是雙側極限，所以在邊界點 `x = a` 也要求雙側可微（也就是 `Q` 在矩形外一點點也要有定義）。這是為了讓 `ftc2'` 的前提「`F` 在 `[a, b]` 上連續」成立。
- **證明思路**：
  1. 內層線性：`∫_cᵈ (Qₓ − P_y) dy = ∫_cᵈ Qₓ dy − ∫_cᵈ P_y dy`。
  2. 外層線性：`∫ₐᵇ (A(x) − B(x)) dx = ∫ₐᵇ A − ∫ₐᵇ B`。
  3. `∬ Qₓ`：Fubini 交換順序，再對 `x` 用 `ftc2'`。
  4. `∬ P_y`：直接對 `y` 用 `ftc2'`。
- **Lean 證明逐段解說**：

```lean
  rw [integral_congr hab (g := fun x => integral (Qx x) c d - integral (Py x) c d)
    (fun x h1 h2 => integral_sub' hcd (hQx.unifOn h1 h2) (hPy.unifOn h1 h2))]
```

第 1 步：內層線性。注意不能直接 `rw [integral_sub']`，因為 `integral_sub'` 需要 `x ∈ [a, b]` 才成立（切片的一致連續性 `hQx.unifOn h1 h2` 需要 `a ≤ x ≤ b`）。所以用 `integral_congr`：「兩個函數在 `[a, b]` 上相等 ⇒ 積分相等」，把外層的被積函數整個換成 `x ↦ ∫ Qx(x,·) − ∫ Py(x,·)`。

```lean
  rw [integral_sub' hab (hQx.integral_unifOn hcd) (hPy.integral_unifOn hcd)]
  congr 1
```

第 2 步：外層線性。`integral_unifOn`（第 132 章）保證 `x ↦ ∫_cᵈ Qx(x, ·)` 也一致連續。改寫後目標是 `∫A − ∫B = (右邊的 Q 項) − (右邊的 P 項)`。`congr 1` 把「`X − Y = X' − Y'`」拆成兩個目標 `X = X'`、`Y = Y'`。

```lean
  · -- `∬ Qₓ`：Fubini，再對 `x` 用微積分基本定理
    rw [fubini hab hcd hQx]
    exact integral_congr hcd fun y h1 h2 =>
      ftc2' hab (fun s hs1 hs2 => continuousAt_of_deriv (hQ s y hs1 hs2 h1 h2))
        (fun s hs1 hs2 => hQ s y (le_of_lt hs1) (le_of_lt hs2) h1 h2) (hQx.swap.unifOn h1 h2)
```

第 3 步：`fubini` 把 `∫ₐᵇ ∫_cᵈ Qx` 換成 `∫_cᵈ ∫ₐᵇ Qx`。再用 `integral_congr` 逐個 `y ∈ [c, d]` 證明 `∫ₐᵇ Qx(·, y) = Q(b, y) − Q(a, y)`：這就是 `ftc2'`，反導數是 `s ↦ Q(s, y)`：
  - 連續性：可微 ⇒ 連續（`continuousAt_of_deriv`）。
  - 導數：`hQ`，其中 `a < s` 要轉成 `a ≤ s`（`le_of_lt`）。
  - 一致連續：`hQx.swap.unifOn h1 h2` 是「固定 `y`，`x ↦ Qx(x, y)`」這個切片的一致連續性。

```lean
  · -- `∬ P_y`：直接對 `y` 用微積分基本定理
    exact integral_congr hab fun x h1 h2 =>
      ftc2' hcd (fun t ht1 ht2 => continuousAt_of_deriv (hP x t h1 h2 ht1 ht2))
        (fun t ht1 ht2 => hP x t h1 h2 (le_of_lt ht1) (le_of_lt ht2)) (hPy.unifOn h1 h2)
```

第 4 步：不需要 Fubini。對每個 `x ∈ [a, b]`，`∫_cᵈ Py(x, ·) = P(x, d) − P(x, c)`，同樣用 `ftc2'`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `R_congr` | 兩函數在 `[a, b]` 上相等 ⇒ 等分 Riemann 和相等 | 用 `R_eq_sum` 展開，每個等分點都在 `[a, b]` 內（`unif_pt_mem`） |
| `integral_congr` | **積分只看 `[a, b]` 上的值**：兩函數在 `[a, b]` 上相等 ⇒ 積分相等 | `R_congr` 給出兩個 Riemann 和數列相等（`funext`），展開 `integral` 後改寫 |
| `R_sub` | `R(f − g) = R f − R g` | 展開成有限和，`sumRange_neg'`、`sumRange_add` 合併 |
| `integral_sub'` | 一致連續模版本：`∫(f − g) = ∫f − ∫g` | `integral_eq_of_tendsTo`：Riemann 和數列 `R f − R g` 收斂到 `∫f − ∫g` |
| `unifOn2_const` | 常數函數在矩形上一致連續 | 取 `δ = 1`，函數差為 0，`grind [abs]` |
| `green_area` | `∬ (1 − 0) = (b − a)(d − c)` | 套 `green_rect`，`Q = x`、`P = 0`，再用 `integral_const` |

## 本章值得注意的 Lean 寫法

- **`integral_congr` 取代 `rw` 的模式**：當改寫只在某個範圍內成立（例如需要 `a ≤ x ≤ b`），不能直接 `rw`，因為 `rw` 需要「對所有 `x`」都成立的等式。本章的做法是先證「在 `[a, b]` 上逐點相等」，再用 `integral_congr` 換掉整個被積函數。這是處理「只在區間上有好性質」函數的標準手法。
- **`congr 1`**：把 `f A B = f A' B'` 這類目標拆成 `A = A'`、`B = B'`。數字 `1` 表示只拆一層。
- **`funext`**：函數外延性（function extensionality），「兩個函數在每一點相等 ⇒ 兩函數相等」。`integral_congr` 中 `funext (R_congr hab h)` 把「對每個 `n`，`R f a b n = R g a b n`」變成「數列 `R f a b = R g a b`」。
- **`hQx.swap.unifOn h1 h2`**：點記法可以串接。先 `swap`（交換兩個變數），再取切片。
- **具名引數指定函數**：`green_area` 中 `green_rect (P := fun _ _ => 0) (Q := fun x _ => x) …`，用 `_` 表示不使用的參數。

## 小結

本章把上一章的 Fubini 定理和微積分基本定理結合，證明了矩形上的 Green 定理，並示範用它算矩形面積。新加的 `ftc2'`、`integral_congr`、`integral_sub'` 讓「只在區間上有一致連續性」的函數也能套用微積分基本定理與線性。第 134 章（`Leibniz` 級數）會用 `integral_congr` 換掉被積函數，第 159 章（`CauchyRect`）則用 Green 定理證明複變函數在矩形上的 Cauchy 積分定理。
