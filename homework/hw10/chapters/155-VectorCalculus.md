# 第 155 章　VectorCalculus：平面向量微積分（微分部分）與 Schwarz 定理

> 原始檔：`Minilib/VectorCalculus.lean`（約 305 行）　依賴：`Geometry`（第 150 章）、`RealAnalysis`（第 14 章）；間接用到 `Limits`（第 13 章）　新增公理：無

## 本章重點

本章把一維微分（第 13 章 `Limits` 的 `HasDerivAt`）推廣到**平面 `ℝ²`**，建立向量微積分的微分部分：

1. **平面曲線**的速度向量（逐分量求導），以及加法、縮放、內積的乘積法則；招牌結果之一是「**圓上的切向量垂直於半徑**」（`tangent_perp_radius`）。
2. **偏導數**、**梯度**、**散度**、**二維旋度**的定義與幾個例子。
3. 給平面裝上「方框距離」`boxDist`，讓第 13 章的泛型極限、連續直接適用於兩變數函數 `Point → Real`。
4. 本章的重頭戲：**Schwarz 定理**（`schwarz`）——混合偏導數在附近存在、且在該點連續時，`f_xy = f_yx`；推論**梯度場的旋度為零**（`curl_grad`）。

整個模組沒有新增公理。下一章 `FDeriv`（第 156 章）會在這個基礎上做全微分與多變數鏈式法則。

## 數學背景

### 平面曲線與速度

一條**平面曲線**是一個函數 `γ : ℝ → ℝ²`，`γ(t) = (x(t), y(t))`，可以想成「時間 `t` 時質點的位置」。它的**速度向量**就是逐分量求導：`γ'(t) = (x'(t), y'(t))`。所以平面曲線的微分完全可以重用一維導數。

內積 `γ · η = γ₁η₁ + γ₂η₂` 是兩個一維乘積的和，因此一維的乘積法則立刻給出

```
(γ · η)' = γ' · η + γ · η'
```

**圓上的切向量垂直於半徑**：若質點始終在以原點為圓心的圓上，即 `|γ(s)|² = γ(s)·γ(s) = R`（常數），則對兩邊微分得 `2 γ(t)·γ'(t) = 0`，所以 `γ(t) · γ'(t) = 0`——位置向量（半徑）與速度向量（切線方向）垂直。

### 偏導數、梯度、散度、旋度

對兩變數函數 `f(x, y)`：

- **偏導數**（partial derivative）`∂f/∂x`：把 `y` 固定住，只把 `f` 看成 `x` 的一維函數來求導。`∂f/∂y` 同理。
- **梯度**（gradient）`∇f = (∂f/∂x, ∂f/∂y)`：指向 `f` 增加最快方向的向量。
- **向量場**（vector field）`F : ℝ² → ℝ²`，在每個點放一個向量（例如風速圖）。
- **散度**（divergence）`div F = ∂F₁/∂x + ∂F₂/∂y`：衡量「從一點往外流出」的程度。
- **二維旋度**（curl）`curl F = ∂F₂/∂x − ∂F₁/∂y`：衡量「繞著一點旋轉」的程度。在二維它是一個純量。

例子：`F(x, y) = (x, y)`（從原點往外指）散度是 2；`F(x, y) = (−y, x)`（逆時針旋轉）旋度是 2。

### Schwarz 定理

**混合偏導數**：`f_xy` 表示「先對 `x` 偏微分得到 `f_x`，再對 `y` 偏微分」；`f_yx` 則順序相反。微積分課本上有一個重要的定理：

> **Schwarz 定理**（又名 Clairaut 定理）：若 `f_x, f_y, f_xy, f_yx` 在點 `p` 附近都存在，且 `f_xy`、`f_yx` 在 `p` 連續，則 `f_xy(p) = f_yx(p)`。

（沒有連續性的話，這個等式可能不成立，有經典反例。）

紙筆證明的核心是**二階差分**：

```
Δ(h) = f(x+h, y+h) − f(x+h, y) − f(x, y+h) + f(x, y)
```

這個量對 `x`、`y` 是對稱的，可以用兩種順序拆解：

- 看成 `φ(s) = f(s, y+h) − f(s, y)` 在 `s = x+h` 與 `s = x` 的差。對 `φ` 用**均值定理**（mean value theorem，MVT：可微函數在區間兩端的差 = 某內點的導數 × 區間長）得到 `Δ(h) = (f_x(ξ, y+h) − f_x(ξ, y)) · h`；再對 `t ↦ f_x(ξ, t)` 用一次均值定理，得到 `Δ(h) = f_xy(ξ, η) · h · h`，其中 `(ξ, η)` 在以 `p` 為角、邊長 `h` 的小正方形內部。
- 換個順序拆，同理得到 `Δ(h) = f_yx(ξ', η') · h · h`。

於是 `f_xy(ξ, η) = f_yx(ξ', η')`。讓 `h → 0`，兩個點都趨近 `p`，再用連續性就得到 `f_xy(p) = f_yx(p)`。

**推論（梯度場無旋）**：若 `F = ∇f = (f_x, f_y)`，則 `curl F = ∂(f_y)/∂x − ∂(f_x)/∂y = f_yx − f_xy = 0`。

### 方框距離

要談「兩變數函數在 `p` 連續」，需要知道「`q` 靠近 `p`」是什麼意思。本章用**方框距離**

```
boxDist(p, q) = max(|p.1 − q.1|, |p.2 − q.2|)
```

（兩個座標差中較大的那個）。它的「球」是正方形而不是圓形，但它跟歐氏距離定義出同樣的「靠近」概念，又不需要開根號，計算方便。

## 定義與符號

本章在 `namespace Point` 裡。`Point` 是第 150 章定義的 `Real × Real`，`p.1`、`p.2` 是兩個座標；`dot`（內積）、`scale c u`（純量乘 `c·u`）、`zero`（原點）、`+`（向量加法）也都來自第 150 章。

### 曲線的速度

```lean
/-- 曲線 `γ` 在 `t` 的速度向量為 `v`：兩個分量各自可微。 -/
def HasCurveDeriv (γ : Real → Point) (t : Real) (v : Point) : Prop :=
  HasDerivAt (fun s => (γ s).1) t v.1 ∧ HasDerivAt (fun s => (γ s).2) t v.2
```

- `γ`：平面曲線；`t`：時間點；`v`：候選的速度向量。
- 意思是：第一分量函數 `s ↦ (γ s).1` 在 `t` 的導數是 `v.1`，**且**第二分量的導數是 `v.2`。
- 本庫的導數都寫成「`HasDerivAt f a d`：`f` 在 `a` 的導數是 `d`」這種**關係**形式（第 13 章），而不是一個「求導函式」。

### 偏導數、梯度、散度、旋度

```lean
def HasPartialX (f : Point → Real) (p : Point) (d : Real) : Prop :=
  HasDerivAt (fun x => f (x, p.2)) p.1 d

def HasPartialY (f : Point → Real) (p : Point) (d : Real) : Prop :=
  HasDerivAt (fun y => f (p.1, y)) p.2 d

def HasGrad (f : Point → Real) (p : Point) (g : Point) : Prop :=
  HasPartialX f p g.1 ∧ HasPartialY f p g.2

def HasDiv (F : Point → Point) (p : Point) (d : Real) : Prop :=
  ∃ a b, HasPartialX (fun q => (F q).1) p a ∧ HasPartialY (fun q => (F q).2) p b ∧ d = a + b

def HasCurl (F : Point → Point) (p : Point) (c : Real) : Prop :=
  ∃ a b, HasPartialX (fun q => (F q).2) p a ∧ HasPartialY (fun q => (F q).1) p b ∧ c = a - b
```

- `HasPartialX f p d`：把 `y` 固定成 `p.2`，函數 `x ↦ f(x, p.2)` 在 `x = p.1` 的導數是 `d`，即 `∂f/∂x (p) = d`。`HasPartialY` 同理。
- `HasGrad f p g`：`g` 是 `f` 在 `p` 的梯度，即 `g = (∂f/∂x, ∂f/∂y)`。
- `HasDiv F p d`：存在 `a = ∂F₁/∂x`、`b = ∂F₂/∂y`，且 `d = a + b`。用「存在」包裝是因為偏導數是關係而不是函式。
- `HasCurl F p c`：存在 `a = ∂F₂/∂x`、`b = ∂F₁/∂y`，且 `c = a − b`。

### 方框距離與距離空間實例

```lean
noncomputable def boxDist (p q : Point) : Real := max (abs (p.1 - q.1)) (abs (p.2 - q.2))

noncomputable instance instDistSpaceBox : DistSpace Point Real where
  dist := boxDist
```

- `DistSpace X F`（第 13 章）是一個型別類別，只有一個欄位 `dist : X → X → F`。第 13 章的 `TendsTo`（極限）、`ContinuousAt`（連續）都是對任何 `DistSpace` 寫的泛型定義。
- 這個實例告訴 Lean：「在 `Point` 上，距離就用 `boxDist`」。於是 `ContinuousAt fxy p` 就自動展開成「`∀ ε > 0, ∃ δ > 0, ∀ q ≠ p, boxDist q p < δ → |fxy q − fxy p| < ε`」。

### 二階差分

```lean
noncomputable def secondDiff (f : Point → Real) (p : Point) (h : Real) : Real :=
  f (p.1 + h, p.2 + h) - f (p.1 + h, p.2) - (f (p.1, p.2 + h) - f (p.1, p.2))
```

就是上面的 `Δ(h)`：正方形四個角的值「右上 − 右下 − 左上 + 左下」。

## 招牌定理精講

### 定理：`Minilib.Point.tangent_perp_radius`

- **Lean 敘述**：

```lean
theorem tangent_perp_radius {γ : Real → Point} {t R : Real} {v : Point}
    (hR : ∀ s, dot (γ s) (γ s) = R) (hγ : HasCurveDeriv γ t v) : dot (γ t) v = 0 := by
```

- **白話翻譯**：
  - `hR`：對所有時間 `s`，`|γ(s)|² = R`，即曲線始終在以原點為圓心的圓上。
  - `hγ`：曲線在時間 `t` 的速度是 `v`。
  - 結論：`γ(t) · v = 0`，位置向量與速度向量垂直。

- **證明思路**：`s ↦ γ(s)·γ(s)` 是常數函數 `R`，導數為 0；另一方面由內積乘積法則，它的導數是 `v·γ(t) + γ(t)·v = 2 γ(t)·v`。導數唯一，所以 `2 γ(t)·v = 0`，故 `γ(t)·v = 0`。

- **Lean 證明逐段解說**：

```lean
  have hconst : (fun s => dot (γ s) (γ s)) = fun _ => R := funext hR
  have h1 := curve_dot hγ hγ
  rw [hconst] at h1
```

`funext hR` 把「逐點相等」升級成「函數相等」。`curve_dot hγ hγ` 是內積乘積法則用在 `η = γ` 的情形：`s ↦ γ(s)·γ(s)` 的導數是 `v·γ(t) + γ(t)·v`。用 `hconst` 把函數改寫成常數函數 `fun _ => R`。

```lean
  have h2 := deriv_unique (deriv_const R t) h1
  rw [dot_comm v (γ t)] at h2
  exact eq_zero_of_add_self h2.symm
```

常數函數的導數是 0（`deriv_const`），再用**導數唯一**（`deriv_unique`，本章由第 13 章的 `lim_unique` 包裝而來）得到 `0 = v·γ(t) + γ(t)·v`。`dot_comm` 交換內積順序變成 `0 = γ(t)·v + γ(t)·v`。最後 `eq_zero_of_add_self`（第 4 章：`a + a = 0 ⇒ a = 0`）收尾。

### 定理：`Minilib.Point.secondDiff_xy`（Schwarz 的核心引理）

- **Lean 敘述**：

```lean
theorem secondDiff_xy {f fx fxy : Point → Real} {p : Point} {r h : Real}
    (hh : 0 < h) (hhr : h < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfxy : ∀ q, boxDist q p < r → HasPartialY fx q (fxy q)) :
    ∃ ξ η, p.1 < ξ ∧ ξ < p.1 + h ∧ p.2 < η ∧ η < p.2 + h ∧
      secondDiff f p h = fxy (ξ, η) * h * h := by
```

- **白話翻譯**：
  - `fx`、`fxy`：候選的偏導函數 `f_x` 與 `f_xy`。
  - `hfx`：在 `p` 的方框鄰域（半徑 `r`）內每一點，`f` 對 `x` 的偏導數是 `fx q`。
  - `hfxy`：在同一鄰域內，`fx` 對 `y` 的偏導數是 `fxy q`。
  - `0 < h < r`：小正方形的邊長，比鄰域半徑小。
  - 結論：存在小正方形內部的一點 `(ξ, η)`，使 `Δ(h) = f_xy(ξ, η) · h · h`。

- **證明思路**：兩次均值定理（見數學背景）。先對 `φ(s) = f(s, y+h) − f(s, y)` 在 `[x, x+h]` 上用，再對 `ψ(t) = f_x(ξ, t)` 在 `[y, y+h]` 上用。中間需要反覆確認「用到的點都在鄰域內」。

- **Lean 證明逐段解說**：

```lean
  have hlt : ∀ c : Real, c < c + h := fun c => lt_add_of_pos hh
  have box : ∀ x y, p.1 ≤ x → x ≤ p.1 + h → p.2 ≤ y → y ≤ p.2 + h → boxDist (x, y) p < r :=
    fun x y h1 h2 h3 h4 => boxDist_lt (lt_of_le_of_lt (abs_sub_le_of_mem h1 h2) hhr)
      (lt_of_le_of_lt (abs_sub_le_of_mem h3 h4) hhr)
```

準備工作。`box` 說：閉正方形 `[p.1, p.1+h] × [p.2, p.2+h]` 內的點都在鄰域內——每個座標差 `≤ h < r`（`abs_sub_le_of_mem`），所以方框距離 `< r`（`boxDist_lt`）。

```lean
  obtain ⟨ξ, hξ1, hξ2, hφ⟩ := mvt_mul (g := fun s => f (s, p.2 + h) - f (s, p.2))
    (g' := fun s => fx (s, p.2 + h) - fx (s, p.2)) (hlt p.1)
    (fun x h1 h2 => deriv_sub (hfx (x, p.2 + h) (box x _ h1 h2 hyh (le_refl _)))
      (hfx (x, p.2) (box x _ h1 h2 hy0 hyh)))
```

第一次均值定理。`mvt_mul` 是本章包裝的乘法形式：`g(b) − g(a) = g'(c)·(b − a)`。`(g := …)` 這種寫法是**具名引數**，明確指定隱式參數 `g`、`g'` 是什麼。導數條件由 `deriv_sub`（差的導數 = 導數的差）加上兩次 `hfx` 給出。得到 `ξ ∈ (p.1, p.1+h)` 和等式 `hφ`。

```lean
  obtain ⟨η, hη1, hη2, hψ⟩ := mvt_mul (g := fun t => fx (ξ, t)) (g' := fun t => fxy (ξ, t))
    (hlt p.2) (fun y h1 h2 => hfxy (ξ, y) (box ξ y hξ1' hξ2' h1 h2))
  refine ⟨ξ, η, hξ1, hξ2, hη1, hη2, ?_⟩
```

第二次均值定理：對 `t ↦ f_x(ξ, t)` 在 `[p.2, p.2+h]` 上用，導數由 `hfxy` 給出，得到 `η` 和 `hψ`。然後用 `refine` 提交 `ξ, η` 與四個範圍條件，只留下等式。

```lean
  rw [e1] at hφ
  rw [e2] at hψ
  have hD : secondDiff f p h
      = (f (p.1 + h, p.2 + h) - f (p.1 + h, p.2)) - (f (p.1, p.2 + h) - f (p.1, p.2)) := rfl
  rw [hD, hφ]
  show (fx (ξ, p.2 + h) - fx (ξ, p.2)) * h = _
  rw [hψ]
```

把 `(p.1 + h) − p.1` 化成 `h`，把 `secondDiff` 展開成 `φ(x+h) − φ(x)` 的形狀（`rfl`：兩邊在定義上完全相同）。代入 `hφ` 得 `(f_x(ξ, y+h) − f_x(ξ, y)) · h`，再代入 `hψ` 就是 `f_xy(ξ, η) · h · h`。

`secondDiff_yx` 是對稱的版本（先對 `y` 再對 `x`），證法相同，只是 `hD` 需要 `unfold secondDiff; grind` 重新排列四項。

### 定理：`Minilib.Point.schwarz`

- **Lean 敘述**：

```lean
theorem schwarz {f fx fy fxy fyx : Point → Real} {p : Point} {r : Real} (hr : 0 < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfy : ∀ q, boxDist q p < r → HasPartialY f q (fy q))
    (hfxy : ∀ q, boxDist q p < r → HasPartialY fx q (fxy q))
    (hfyx : ∀ q, boxDist q p < r → HasPartialX fy q (fyx q))
    (hc1 : ContinuousAt fxy p) (hc2 : ContinuousAt fyx p) : fxy p = fyx p := by
```

- **白話翻譯**：在 `p` 的方框鄰域（半徑 `r > 0`）內，`f_x`、`f_y`、`f_xy`、`f_yx` 都存在（`hfx`～`hfyx`），而且 `f_xy`、`f_yx` 在 `p` 連續（`hc1`、`hc2`）。結論：`f_xy(p) = f_yx(p)`，混合偏導數與求導順序無關。

- **證明思路**：要證 `a = b`，只要證「對任意 `ε > 0`，`|a − b| < ε`」（任意小則相等）。給定 `ε`：
  1. 由連續性，取 `δ₁`、`δ₂` 使 `f_xy`、`f_yx` 在 `p` 的 `δ` 範圍內與 `p` 的值相差 `< ε/2`。
  2. 取 `h = min(δ₁, δ₂, r)/2`，則 `0 < h`，且 `h < δ₁, δ₂, r`。
  3. 由兩個核心引理，`f_xy(ξ, η) · h² = Δ(h) = f_yx(ξ', η') · h²`，消去 `h` 得 `f_xy(ξ, η) = f_yx(ξ', η')`。
  4. `(ξ, η)`、`(ξ', η')` 都在小正方形內，離 `p` 不到 `h`，所以由第 1 步，
     `|f_xy(p) − f_yx(p)| ≤ |f_xy(ξ,η) − f_xy(p)| + |f_yx(ξ',η') − f_yx(p)| < ε/2 + ε/2 = ε`。

- **Lean 證明逐段解說**：

```lean
  refine eq_of_abs_sub_lt fun ε hε => ?_
  obtain ⟨δ1, hδ1, h1⟩ := hc1 (half ε) (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hc2 (half ε) (half_pos hε)
```

`eq_of_abs_sub_lt` 是本章證的「任意小則相等」。`hc1 (half ε) …` 直接把連續性（展開後就是 ε-δ 敘述）套用在 `ε/2` 上，取出 `δ₁` 與性質 `h1`。這是第 1 步。

```lean
  have hm : 0 < min (min δ1 δ2) r := lt_min (lt_min hδ1 hδ2) hr
  let h := half (min (min δ1 δ2) r)
  have hh : 0 < h := half_pos hm
  have hlt : h < min (min δ1 δ2) r := half_lt_self hm
  have hhr : h < r := lt_of_lt_of_le hlt (min_le_right _ _)
  have hh1 : h < δ1 := …
  have hh2 : h < δ2 := …
```

第 2 步：用 `let` 定義區域變數 `h`，並推出 `h` 比三個量都小。

```lean
  obtain ⟨ξ, η, a1, a2, a3, a4, hA⟩ := secondDiff_xy hh hhr hfx hfxy
  obtain ⟨ξ', η', b1, b2, b3, b4, hB⟩ := secondDiff_yx hh hhr hfy hfyx
  have hne : h ≠ 0 := Ne.symm hh.right
  have heq : fxy (ξ, η) = fyx (ξ', η') :=
    mul_right_cancel hne (mul_right_cancel hne (by rw [← hA, ← hB]))
```

第 3 步：兩個核心引理各給出一點；`hA : Δ(h) = f_xy(ξ,η)·h·h`、`hB : Δ(h) = f_yx(ξ',η')·h·h`。`by rw [← hA, ← hB]` 把兩邊都換回 `Δ(h)`（於是相等），再用兩次 `mul_right_cancel`（`x·h = y·h` 且 `h ≠ 0` ⇒ `x = y`）消去兩個 `h`。

```lean
  have near : ∀ x y δ, p.1 < x → x < p.1 + h → p.2 < y → y < p.2 + h → h < δ →
      boxDist (x, y) p < δ := …
  have ne : ∀ x y, p.1 < x → ((x, y) : Point) ≠ p := fun x y hx heq =>
    hx.right (congrArg Prod.fst heq).symm
  have e1 := h1 _ (ne ξ η a1) (near ξ η δ1 a1 a2 a3 a4 hh1)
  have e2 := h2 _ (ne ξ' η' b1) (near ξ' η' δ2 b1 b2 b3 b4 hh2)
```

第 4 步的前半：`near` 說小正方形內部的點離 `p` 的方框距離 `< δ`。`ne` 說這些點不等於 `p`（因為第一座標嚴格大於 `p.1`；`congrArg Prod.fst heq` 從「兩點相等」取出「第一座標相等」）——這是必要的，因為第 13 章的極限定義只看 `x ≠ a` 的點。於是得到 `e1 : |f_xy(ξ,η) − f_xy(p)| < ε/2`、`e2 : |f_yx(ξ',η') − f_yx(p)| < ε/2`。

```lean
  have hsplit : fxy p - fyx p = -(fxy (ξ, η) - fxy p) + (fyx (ξ', η') - fyx p) := by
    rw [heq]; grind
  rw [hsplit]
  refine lt_of_le_of_lt (abs_triangle _ _) ?_
  rw [abs_neg]
  have hs := add_lt_add_of_lt_of_le e1 (le_of_lt e2)
  rwa [half_add] at hs
```

第 4 步的後半：利用 `heq` 把差拆成兩項（`hsplit`），三角不等式（`abs_triangle`）、`|−x| = |x|`（`abs_neg`），再把 `e1`、`e2` 相加，`half_add`（`ε/2 + ε/2 = ε`）收尾。`rwa` 是「`rw` 之後再 `assumption`（用現有假設結束目標）」。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `curve_const` | 常數曲線的速度是零向量 | 兩分量都用 `deriv_const` |
| `curve_line` | 直線 `s ↦ p + s·v` 的速度是 `v` | 每分量用加法、乘法、恆等函數的導數，再 `grind` 化簡 |
| `curve_add` | 曲線相加，速度相加 | 兩分量各用 `deriv_add` |
| `curve_scale` | 曲線乘常數 `c`，速度也乘 `c` | 兩分量各用 `deriv_const_mul` |
| `curve_dot` | 內積乘積法則 `(γ·η)' = γ'·η + γ·η'` | 兩個一維乘積法則相加，`simp only [dot]; grind` 整理 |
| `deriv_unique` | 一維導數唯一 | 直接用第 13 章的 `lim_unique` |
| `grad_fst`、`grad_snd` | 座標函數 `x`、`y` 的梯度是 `(1,0)`、`(0,1)` | 恆等函數與常數函數的導數 |
| `grad_add` | `∇(f + g) = ∇f + ∇g` | 兩個偏導數各用 `deriv_add` |
| `grad_mul` | 梯度乘積法則 `∇(fg) = g·∇f + f·∇g` | 兩個偏導數各用 `deriv_mul`，`grind` 整理 |
| `grad_xy` | 例：`∇(xy) = (y, x)` | 由 `grad_mul` 代入 `grad_fst`、`grad_snd` |
| `div_id` | 例：恆等場 `F(q) = q` 的散度是 `1 + 1` | 直接給出見證 `1, 1` |
| `curl_rot` | 例：旋轉場 `(−y, x)` 的旋度是 `1 + 1` | 見證 `1, −1`，用 `deriv_neg` |
| `mvt_mul` | 均值定理的乘法形式 `g(b) − g(a) = g'(c)(b − a)` | 由第 14 章 `RealAnalysis.MVT` 的除法形式乘回去 |
| `abs_sub_le_of_mem` | `c ≤ x ≤ c + h ⇒ |x − c| ≤ h` | 去絕對值後移項 |
| `boxDist_lt` | 兩個座標差都 `< δ` ⇒ 方框距離 `< δ` | `max_lt` |
| `secondDiff_yx` | 對稱版本：`Δ(h) = f_yx(ξ, η)·h·h` | 與 `secondDiff_xy` 相同，先對 `y` 再對 `x` 用均值定理 |
| `eq_of_abs_sub_lt` | 對所有 `ε > 0` 都有 `|a − b| < ε` ⇒ `a = b` | 反證：若 `a ≠ b` 取 `ε = |a − b|` 得 `|a−b| < |a−b|` 矛盾 |
| `curl_grad` | 梯度場 `(f_x, f_y)` 在 Schwarz 條件下旋度為零 | 見證取 `f_yx(p)`、`f_xy(p)`，由 `schwarz` 得差為 0 |

## 本章值得注意的 Lean 寫法

- **關係式的導數**：`HasDerivAt f a d` 是命題而非函式，所以 `HasDiv`、`HasCurl` 要用 `∃ a b, …` 把偏導數的值「存在地」包起來。要證這類命題就提供見證，例如 `⟨1, 1, deriv_id p.1, deriv_id p.2, rfl⟩`（匿名建構子，見第 1 章）。
- **`deriv_eq_of h e`**：已知導數是 `d`，且 `d = d'`，就得到導數是 `d'`。本章大量用它把乘積法則算出的醜式子換成漂亮的形式，等式部分交給 `grind`。
- **具名引數 `(g := …)`**：呼叫 `mvt_mul` 時直接指定隱式參數 `g`、`g'`，否則 Lean 很難從目標猜出要對哪個函數用均值定理。
- **`instance … : DistSpace Point Real where dist := boxDist`**：宣告型別類別實例。之後所有對 `Point` 的 `ContinuousAt` 都自動使用方框距離（型別類別的概念見第 1 章）。
- **`let h := …`**：在證明中定義區域常數，之後的 `have` 可以直接使用 `h`。
- **`congrArg Prod.fst heq`**：從 `a = b` 得到 `a.1 = b.1`（對等式兩邊套同一個函式）。
- **`rwa`**：`rw` 完再自動用假設結束目標。
- **`cases le_total 0 (a - b) with | inl hn => … | inr hn => …`**：對「`0 ≤ a − b` 或 `a − b ≤ 0`」分情形討論。
- **`refine by_contra fun hne => ?_`**：反證法，`by_contra` 是第 2 章 `Logic` 的定理。

## 小結

本章把一維微分推廣到平面：曲線的速度、偏導數、梯度、散度、旋度，並證明圓上切向量垂直半徑。透過方框距離，把第 13 章的泛型連續性用到兩變數函數上，進而用「二階差分 + 兩次均值定理 + 連續性」證明了 Schwarz 定理（混合偏導可交換）及其推論「梯度場無旋」。下一章 `FDeriv`（第 156 章）直接 `import Minilib.VectorCalculus`，在此基礎上建立全微分與多變數鏈式法則。
