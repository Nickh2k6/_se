# 第 157 章　LineIntegral：線積分與梯度定理

> 原始檔：`Minilib/LineIntegral.lean`（約 90 行）　依賴：`FDeriv`（第 156 章）、`FTC`（第 72 章）；間接用到 `Integral`（第 57 章）、`Geometry`（第 150 章）　新增公理：無

## 本章重點

本章定義平面向量場沿曲線的**線積分** `∫_γ F · dr`，並證明向量微積分中最重要的定理之一——**梯度定理**（`line_integral_grad`，又稱「線積分的微積分基本定理」）：

```
若 F = ∇φ，則 ∫_γ F · dr = φ(γ(b)) − φ(γ(a))
```

也就是說，梯度場的線積分**只看曲線的起點和終點**。由此立刻得到兩個推論：**保守場沿閉曲線的積分為零**（`line_integral_grad_closed`）、**線積分與路徑無關**（`line_integral_grad_indep`）。證明非常短，因為難的部分已經在前面做完了：只要把第 156 章的「曲線上的鏈式法則」接上第 72 章的「微積分基本定理」即可。整個模組沒有新增公理。

## 數學背景

### 線積分是什麼

想像平面上有一個**向量場**（vector field）`F`，在每個點 `p` 放一個向量 `F(p)`——例如每個位置受到的力。一個質點沿著曲線 `γ(t)`（`a ≤ t ≤ b`）移動，它的速度是 `γ'(t)`。在一小段時間 `dt` 內，力對它做的功大約是

```
F(γ(t)) · γ'(t) dt     （力 · 位移，位移 ≈ 速度 × 時間）
```

把所有小段加起來，就是**線積分**（line integral）：

```
∫_γ F · dr = ∫ₐᵇ F(γ(t)) · γ'(t) dt
```

這樣就把一個「沿著曲線」的積分，化成了普通的一維積分。

### 梯度定理

若 `F` 是某個純量函數 `φ` 的**梯度**（`F = ∇φ`），`F` 就叫做**保守場**（conservative field），`φ` 叫做**位勢函數**（potential）。例如重力場就是重力位能的梯度（差一個負號）。

此時被積函數 `∇φ(γ(t)) · γ'(t)` 由第 156 章的鏈式法則正好是 `d/dt φ(γ(t))`。所以

```
∫ₐᵇ ∇φ(γ(t)) · γ'(t) dt = ∫ₐᵇ (φ∘γ)'(t) dt = φ(γ(b)) − φ(γ(a))
```

最後一步是一維的**微積分基本定理**（第 72 章 `ftc2`：導數的積分等於原函數在兩端的差）。

物理意義：在保守力場中，做功只取決於起點與終點，跟走哪條路無關；繞一圈回到原點，總功為零。

### 例子

`φ(x, y) = xy`，`∇φ = (y, x)`。所以向量場 `F(x, y) = (y, x)` 沿任何從 `A` 到 `B` 的曲線，線積分都是 `x_B y_B − x_A y_A`。

## 定義與符號

```lean
/-- **線積分** `∫_γ F · dr = ∫ₐᵇ F(γ(t)) · γ'(t) dt`。 -/
noncomputable def lineIntegral (F : Point → Point) (γ γ' : Real → Point) (a b : Real) : Real :=
  integral (fun t => dot (F (γ t)) (γ' t)) a b
```

- `F : Point → Point`：向量場。
- `γ : Real → Point`：曲線；`γ'`：**另外給定**的速度函數。本庫的導數是關係（`HasCurveDeriv γ t v`，第 155 章），沒有「求導函式」可以直接寫 `γ'`，所以把速度當成一個獨立的參數傳進來，在定理裡再用假設 `HasCurveDeriv γ t (γ' t)` 把兩者連起來。
- `a b`：參數區間。
- `integral f a b`：第 57 章定義的 Riemann 積分 `∫ₐᵇ f`；`dot` 是第 150 章的內積。
- `noncomputable`：Riemann 積分是用極限（`Classical.choose`）定義的，無法執行計算。

注意：`lineIntegral` 的定義本身不檢查 `γ'` 是否真的是 `γ` 的速度；那是各定理的前提。

## 招牌定理精講

### 定理：`Minilib.Point.line_integral_grad`（梯度定理）

- **Lean 敘述**：

```lean
theorem line_integral_grad {φ : Point → Real} {F : Point → Point} {γ γ' : Real → Point} {a b : Real}
    (hab : a ≤ b) (hφ : ∀ t, a ≤ t → t ≤ b → HasFDerivAt φ (γ t) (F (γ t)))
    (hγ : ∀ t, a ≤ t → t ≤ b → HasCurveDeriv γ t (γ' t))
    (hc : ContinuousOn (fun t => dot (F (γ t)) (γ' t)) a b) :
    lineIntegral F γ γ' a b = φ (γ b) - φ (γ a) := by
```

- **白話翻譯**：
  - `hab : a ≤ b`：參數區間合法。
  - `hφ`：對每個 `t ∈ [a, b]`，`φ` 在曲線上的點 `γ(t)` 全微分（第 156 章），梯度是 `F(γ(t))`。也就是「沿著曲線，`F = ∇φ`」。注意只要求在曲線經過的點成立，不必在整個平面。
  - `hγ`：對每個 `t ∈ [a, b]`，`γ` 在 `t` 的速度是 `γ'(t)`。
  - `hc`：被積函數 `t ↦ F(γ(t)) · γ'(t)` 在 `[a, b]` 連續（第 57 章的積分理論需要被積函數連續）。
  - 結論：`∫_γ F · dr = φ(γ(b)) − φ(γ(a))`。

- **證明思路**：
  1. 由鏈式法則，`t ↦ φ(γ(t))` 在每個 `t ∈ [a, b]` 的導數是 `F(γ(t)) · γ'(t)`。
  2. 可微 ⇒ 連續，所以 `φ∘γ` 在 `[a, b]` 連續。
  3. 套用微積分基本定理 `ftc2`：`∫ₐᵇ (φ∘γ)' = φ(γ(b)) − φ(γ(a))`。

- **Lean 證明逐段解說**：

```lean
  have hd : ∀ t, a ≤ t → t ≤ b → HasDerivAt (fun s => φ (γ s)) t (dot (F (γ t)) (γ' t)) :=
    fun t h1 h2 => fderiv_comp_curve (hφ t h1 h2) (hγ t h1 h2)
```

第 1 步。對每個 `t`，把 `hφ`（全微分）和 `hγ`（曲線速度）餵給第 156 章的 `fderiv_comp_curve`，得到 `(φ∘γ)'(t) = F(γ(t)) · γ'(t)`。

```lean
  exact ftc2 (F := fun s => φ (γ s)) hab (fun t h1 h2 => continuousAt_of_deriv (hd t h1 h2))
    (fun t h1 h2 => hd t (le_of_lt h1) (le_of_lt h2)) hc
```

第 2、3 步一起完成。第 72 章 `ftc2` 的敘述是：

```lean
theorem ftc2 {F f : Real → Real} {a b : Real} (hab : a ≤ b) (hF : ContinuousOn F a b)
    (hd : ∀ t, a < t → t < b → HasDerivAt F t (f t)) (hf : ContinuousOn f a b) :
    integral f a b = F b - F a
```

這裡用具名引數 `(F := fun s => φ (γ s))` 指定原函數是 `φ∘γ`。四個前提依序是：

- `hab`；
- `φ∘γ` 在 `[a, b]` 連續：用第 13 章的 `continuousAt_of_deriv`（可微 ⇒ 連續）配上 `hd`；
- 在開區間 `(a, b)` 內導數是被積函數：`hd` 要的是閉區間條件 `a ≤ t`，而這裡給的是 `a < t`，所以用 `le_of_lt` 把嚴格不等式放寬；
- 被積函數連續：`hc`。

`ftc2` 的結論 `integral f a b = F b − F a`，左邊在定義上正好就是 `lineIntegral F γ γ' a b`（`lineIntegral` 只是 `integral` 的包裝），所以 `exact` 直接成立。

### 定理：`Minilib.Point.line_integral_grad_indep`（與路徑無關）

- **Lean 敘述**：

```lean
theorem line_integral_grad_indep {φ : Point → Real} {F : Point → Point} {γ γ' η η' : Real → Point}
    {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hφ : ∀ p, HasFDerivAt φ p (F p))
    (hγ : ∀ t, a ≤ t → t ≤ b → HasCurveDeriv γ t (γ' t))
    (hη : ∀ t, c ≤ t → t ≤ d → HasCurveDeriv η t (η' t))
    (hcγ : ContinuousOn (fun t => dot (F (γ t)) (γ' t)) a b)
    (hcη : ContinuousOn (fun t => dot (F (η t)) (η' t)) c d)
    (hs : γ a = η c) (he : γ b = η d) :
    lineIntegral F γ γ' a b = lineIntegral F η η' c d := by
```

- **白話翻譯**：
  - 兩條曲線：`γ`（參數區間 `[a, b]`，速度 `γ'`）與 `η`（參數區間 `[c, d]`，速度 `η'`）。
  - `hφ`：這次要求 `F = ∇φ` 在**整個平面**成立（因為兩條曲線可能走不同的地方）。
  - `hγ`、`hη`：速度假設；`hcγ`、`hcη`：被積函數連續。
  - `hs`、`he`：兩條曲線的起點相同、終點相同。
  - 結論：保守場 `F` 沿兩條曲線的線積分相等。

- **證明思路**：兩邊都用梯度定理化成「`φ`（終點）− `φ`（起點）」，起終點相同，所以相等。

- **Lean 證明逐段解說**：

```lean
  rw [line_integral_grad hab (fun t _ _ => hφ _) hγ hcγ, line_integral_grad hcd (fun t _ _ => hφ _) hη hcη,
    hs, he]
```

一行完成：兩次 `rw` 用梯度定理把左右兩邊都改寫成 `φ(γ b) − φ(γ a)` 和 `φ(η d) − φ(η c)`；梯度定理要的 `hφ` 是「對區間內每個 `t`」的版本，用 `fun t _ _ => hφ _` 從「對所有點」的版本得到（兩個 `_` 是用不到的區間條件）。最後用 `hs`、`he` 把 `γ a`、`γ b` 換成 `η c`、`η d`，兩邊變得一模一樣，`rw` 會自動以 `rfl` 結束。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `lineIntegral_add` | `∫_γ (F + G) = ∫_γ F + ∫_γ G`（被積函數連續） | `unfold` 後用第 57 章 `integral_add`，`congr 1; funext t` 再用內積對加法的線性 `dot_add_left` |
| `lineIntegral_scale` | `∫_γ cF = c ∫_γ F` | 第 57 章 `integral_const_mul` 加上 `dot_scale_left` |
| `line_integral_grad_closed` | 閉曲線 `γ(a) = γ(b)` 上保守場的環路積分為 0 | 梯度定理改寫成 `φ(γ b) − φ(γ a)`，代入 `hclosed` 後 `grind`（`x − x = 0`） |
| `line_integral_xy` | 例：`F(x,y) = (y,x)` 沿任何可微曲線的線積分 = `x_B y_B − x_A y_A` | 梯度定理取 `φ = xy`，全微分由第 156 章 `fderiv_xy` 提供 |

## 本章值得注意的 Lean 寫法

- **把速度當參數 `γ'`**：因為導數是關係而不是函式，線積分的定義需要使用者另外提供速度函數，再由 `HasCurveDeriv γ t (γ' t)` 保證它是對的。這是「關係式導數」設計下常見的寫法。
- **`congr 1; funext t`**（在 `lineIntegral_add`）：目標形如 `integral f a b = integral g a b`。`congr 1` 把它化簡成「對應的參數相等」，也就是 `f = g`（`a`、`b` 本來就相同）；再用 `funext t` 化成逐點相等。
- **具名引數 `(F := …)`、`(φ := …)`**：直接指定隱式參數的值。`ftc2` 的隱式參數 `F` 是原函數，`line_integral_xy` 中 `(φ := fun q => q.1 * q.2)` 指定位勢函數；如果不指定，Lean 無法從目標猜出 `φ`。
- **`fun t _ _ => hφ _`**：把「對所有點成立」的假設轉成「對區間內的 `t` 成立」的假設，多出來的兩個區間條件用 `_` 忽略。
- **`le_of_lt`**：嚴格不等式 ⇒ 非嚴格不等式，用來配合開區間／閉區間的前提差異。

## 小結

本章把第 156 章的曲線鏈式法則與第 72 章的微積分基本定理結合，以短短數行證明了梯度定理：保守場的線積分只看端點，因而沿閉曲線為零、且與路徑無關。目前函式庫中沒有其他模組再 `import Minilib.LineIntegral`（只被總匯入檔 `Minilib.lean` 收錄）；與它相關的 Green 定理則在另一條路線（第 133 章 `Green`）以二重積分處理。
