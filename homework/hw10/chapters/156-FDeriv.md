# 第 156 章　FDeriv：平面上的全微分與鏈式法則

> 原始檔：`Minilib/FDeriv.lean`（約 450 行）　依賴：`VectorCalculus`（第 155 章）；間接用到 `Geometry`（第 150 章）、`Limits`（第 13 章）、`RealAnalysis`（第 14 章）　新增公理：無

## 本章重點

第 155 章只有「偏導數」——沿著座標軸方向的導數。但只有偏導數其實不夠：有些函數兩個偏導數都存在，卻在該點連不連續都有問題。本章引進更強的**全微分**（total derivative，又稱 Fréchet 導數）：函數在一點附近可以被一個「線性函數」很好地近似。主要結果有：

1. **全微分 ⇒ 偏導數存在且等於梯度**（`fderiv_grad`），**全微分 ⇒ 連續**（`fderiv_continuousAt`），以及加法、常數倍的線性法則。
2. **C¹ 判準**（`fderiv_of_continuous_partials`）：偏導數在附近存在、且在該點連續 ⇒ 全微分存在。這是實務上最常用來「證明一個函數可微」的方法。
3. **曲線上的鏈式法則**（`fderiv_comp_curve`）：`d/dt f(γ(t)) = ∇f(γ(t)) · γ'(t)`。

整個模組沒有新增公理。下一章 `LineIntegral`（第 157 章）會用鏈式法則證明「線積分的基本定理」。

## 數學背景

### 為什麼需要全微分

一維函數 `φ` 在 `a` 可微、導數是 `d`，等價於：

```
φ(x) ≈ φ(a) + d · (x − a)，誤差比 |x − a| 小得多
```

也就是「在 `a` 附近，`φ` 長得像一條直線」。兩變數函數 `f(x, y)` 的對應概念是：在 `p` 附近，`f` 長得像一個**平面**：

```
f(q) ≈ f(p) + g · (q − p) = f(p) + g₁ (q₁ − p₁) + g₂ (q₂ − p₂)
```

而且誤差比 `q` 到 `p` 的距離小得多。這裡的向量 `g` 就是梯度。這個條件叫**全微分**。

只有偏導數不夠的原因：偏導數只看沿著 `x` 軸、`y` 軸兩條線上的行為，函數在斜方向上可以亂來。全微分則要求「所有方向同時」都被同一個平面近似。

### 用「誤差 ≤ ε·距離」代替除法

課本常寫 `lim_{q→p} |f(q) − f(p) − g·(q−p)| / |q − p| = 0`。本庫改寫成不帶除法的形式：

```
對任意 ε > 0，存在 δ > 0，使得只要 boxDist(q, p) < δ，就有
|f(q) − f(p) − g·(q − p)| ≤ ε · boxDist(q, p)
```

兩者等價，但不需要處理「`q = p` 時分母為 0」的麻煩（`q = p` 時兩邊都是 0）。距離用第 155 章的方框距離 `boxDist`。

本章開頭先在一維證明同樣的轉換：「`φ'(a) = d`」 ⇔ 「`|φ(x) − φ(a) − d(x − a)| ≤ ε|x − a|`」（`hasDerivAt_of_bound`、`bound_of_hasDerivAt`）。這讓後面所有證明都可以只處理「線性誤差界」這種形狀。

### C¹ 判準的想法

要證 `f` 在 `p` 全微分，把 `f(q) − f(p)` 拆成兩段「只動一個座標」的路：

```
f(q) − f(p) = [f(q₁, q₂) − f(p₁, q₂)] + [f(p₁, q₂) − f(p₁, p₂)]
```

第一段只動 `x`，用均值定理 = `f_x(c₁, q₂) · (q₁ − p₁)`；第二段只動 `y` = `f_y(p₁, c₂) · (q₂ − p₂)`。中間點 `(c₁, q₂)`、`(p₁, c₂)` 都靠近 `p`，由偏導數的連續性，`f_x(c₁, q₂) ≈ f_x(p)`、`f_y(p₁, c₂) ≈ f_y(p)`，所以誤差

```
|f(q) − f(p) − f_x(p)(q₁−p₁) − f_y(p)(q₂−p₂)|
  ≤ |f_x(c₁,q₂) − f_x(p)|·|q₁−p₁| + |f_y(p₁,c₂) − f_y(p)|·|q₂−p₂|
  ≤ (ε/2)·dist + (ε/2)·dist = ε·dist
```

### 鏈式法則的想法

令 `p = γ(t)`。`f(γ(s)) − f(γ(t))` 的誤差拆成兩項：

1. **全微分的誤差**：`f(γ(s)) − f(γ(t)) − g·(γ(s) − γ(t))`，大小 `≤ ε'·dist(γ(s), γ(t))`。
2. **曲線的線性近似誤差**：`g·(γ(s) − γ(t)) − (g·v)(s − t)`，因為 `γ(s) − γ(t) ≈ v(s − t)`。

第 1 項還需要一個事實：可微曲線是「局部 Lipschitz」的，即 `dist(γ(s), γ(t)) ≤ B·|s − t|`（曲線不會瞬間跑很遠）。這樣兩項都 `≤ (ε/2)·|s − t|`，合起來就是 `(f∘γ)'(t) = g · v`。

## 定義與符號

本章沿用第 155 章的 `boxDist`、`HasPartialX`、`HasPartialY`、`HasGrad`、`HasCurveDeriv`，以及第 150 章的 `dot`、`subP`（`subP q p = (q.1 − p.1, q.2 − p.2)`，即向量 `q − p`）、`zero`、`scale`。新增的定義只有一個：

```lean
/-- **全微分**：`f` 在 `p` 可微，梯度為 `g`。 -/
def HasFDerivAt (f : Point → Real) (p : Point) (g : Point) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ q, boxDist q p < δ →
    abs (f q - f p - dot g (subP q p)) ≤ ε * boxDist q p
```

- `f : Point → Real`：兩變數實值函數。
- `p`：在哪一點微分。
- `g : Point`：候選的梯度向量（線性近似的係數）。
- 內容就是上面的「誤差 ≤ ε·距離」：對每個 `ε > 0` 都找得到 `δ > 0`，使得只要 `q` 在 `p` 的 `δ` 方框鄰域內（包含 `q = p`），`f(q)` 與線性近似 `f(p) + g·(q − p)` 的差 `≤ ε · boxDist(q, p)`。

## 招牌定理精講

### 定理：`Minilib.Point.fderiv_continuousAt`

- **Lean 敘述**：

```lean
theorem fderiv_continuousAt {f : Point → Real} {p g : Point} (hf : HasFDerivAt f p g) :
    ContinuousAt f p := by
```

- **白話翻譯**：若 `f` 在 `p` 全微分（梯度 `g`），則 `f` 在 `p` 連續（連續性用第 155 章裝在 `Point` 上的方框距離）。這是「只有偏導數不保證連續，但全微分保證連續」的那一半。

- **證明思路**：令 `K = 1 + |g₁| + |g₂|`。
  1. 用全微分定義取 `ε = 1`，得到 `δ`：在 `δ` 內 `|f(q) − f(p) − g·(q−p)| ≤ 1·d`（`d = boxDist(q,p)`）。
  2. 線性部分本身 `|g·(q − p)| ≤ (|g₁| + |g₂|)·d`（`abs_dot_le`）。
  3. 三角不等式：`|f(q) − f(p)| ≤ d + (|g₁|+|g₂|)d = K·d`。
  4. 只要 `d < ε/K`，就有 `K·d < ε`。所以取 `min(δ, ε/K)` 即可。

- **Lean 證明逐段解說**：

```lean
  intro ε hε
  have hK : 0 < 1 + (abs g.1 + abs g.2) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  obtain ⟨δ, hδ, hb⟩ := hf 1 zero_lt_one
  refine ⟨min δ (ε / (1 + (abs g.1 + abs g.2))), lt_min hδ (div_pos hε hK), fun q _ hq => ?_⟩
```

`ContinuousAt` 展開就是 ε-δ 敘述，所以直接 `intro ε hε`。`hK` 是 `K > 0`。`hf 1 zero_lt_one` 是第 1 步。`refine` 給出 `δ' = min(δ, ε/K)`；`fun q _ hq` 中的 `_` 是「`q ≠ p`」這個假設，這裡用不到所以不命名。

```lean
  have hsplit : f q - f p = (f q - f p - dot g (subP q p)) + dot g (subP q p) := by
    grind
  show abs (f q - f p) < ε
  rw [hsplit]
  refine lt_of_le_of_lt (abs_triangle _ _) ?_
  have h1 := add_le_add (hb q hq1) (abs_dot_le g q p)
  rw [← Ring.right_distrib] at h1
```

把 `f(q) − f(p)` 拆成「誤差 + 線性部分」，用三角不等式（`abs_triangle`），再把第 1、2 步的估計相加，`right_distrib` 合併成 `(1 + (|g₁|+|g₂|))·d`。這是第 2、3 步。

```lean
  refine lt_of_le_of_lt h1 ?_
  have h2 := mul_lt_mul_left hq2 hK
  rwa [mul_comm (1 + (abs g.1 + abs g.2)) (ε / _), div_mul_cancel _ _ (Ne.symm hK.right)] at h2
```

第 4 步：`d < ε/K` 兩邊乘 `K` 得 `K·d < (ε/K)·K = ε`（`div_mul_cancel`）。

### 定理：`Minilib.Point.fderiv_of_continuous_partials`（C¹ 判準）

- **Lean 敘述**：

```lean
theorem fderiv_of_continuous_partials {f fx fy : Point → Real} {p : Point} {r : Real}
    (hr : 0 < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfy : ∀ q, boxDist q p < r → HasPartialY f q (fy q))
    (hcx : ContinuousAt fx p) (hcy : ContinuousAt fy p) :
    HasFDerivAt f p (fx p, fy p) := by
```

- **白話翻譯**：
  - `fx`、`fy`：候選的偏導函數。
  - `hfx`、`hfy`：在 `p` 的方框鄰域（半徑 `r > 0`）內每一點，`f` 的兩個偏導數分別是 `fx q`、`fy q`。
  - `hcx`、`hcy`：`fx`、`fy` 在 `p` 連續。
  - 結論：`f` 在 `p` 全微分，梯度是 `(fx p, fy p)`。

  （名稱裡的 C¹ 指「一階偏導數連續」；這裡只要求在 `p` 這一點連續。）

- **證明思路**：見數學背景「C¹ 判準的想法」。

- **Lean 證明逐段解說**：

```lean
  intro ε hε
  obtain ⟨δx, hδx, hx⟩ := continuousAt_le hcx (half_pos hε)
  obtain ⟨δy, hδy, hy⟩ := continuousAt_le hcy (half_pos hε)
  refine ⟨min (min δx δy) r, lt_min (lt_min hδx hδy) hr, fun q hq => ?_⟩
```

由連續性取 `δx`、`δy`，使偏導數在範圍內與 `p` 的值相差 `≤ ε/2`。`continuousAt_le` 是本章的小引理：連續性的「`≤` 版本」，而且連 `q = p` 也成立（原本極限定義排除 `q = p`）。`δ` 取三者最小值。

```lean
  -- 沿 y = q₂ 從 p₁ 走到 q₁
  obtain ⟨c1, hc1, e1⟩ := mvt_between (g := fun s => f (s, q.2)) (g' := fun s => fx (s, q.2))
    (x := p.1) (y := q.1) (fun t ht => …)
  -- 沿 x = p₁ 從 p₂ 走到 q₂
  obtain ⟨c2, hc2, e2⟩ := mvt_between (g := fun t => f (p.1, t)) (g' := fun t => fy (p.1, t))
    (x := p.2) (y := q.2) (fun t ht => …)
```

兩次均值定理（省略了「中間點都在鄰域內」的距離檢查）。這裡用本章的 `mvt_between`：與第 155 章的 `mvt_mul` 不同，它**不要求 `x < y`**（`q₁` 可能比 `p₁` 小），中間點 `c` 的位置用 `|c − x| ≤ |y − x|` 描述。得到 `e1 : f(q₁,q₂) − f(p₁,q₂) = f_x(c₁,q₂)(q₁−p₁)`、`e2 : f(p₁,q₂) − f(p₁,p₂) = f_y(p₁,c₂)(q₂−p₂)`。

```lean
  have b1 : abs (fx (c1, q.2) - fx p) ≤ half ε := hx _ (…)
  have b2 : abs (fy (p.1, c2) - fy p) ≤ half ε := hy _ (…)
```

中間點靠近 `p`，所以偏導數的值與 `p` 處相差 `≤ ε/2`。

```lean
  have hsplit : f q - f p - dot (fx p, fy p) (subP q p)
      = (fx (c1, q.2) - fx p) * (q.1 - p.1) + (fy (p.1, c2) - fy p) * (q.2 - p.2) := by
    have e1' : f q - f (p.1, q.2) = fx (c1, q.2) * (q.1 - p.1) := e1
    have e2' : f (p.1, q.2) - f p = fy (p.1, c2) * (q.2 - p.2) := e2
    have e3 : f q - f p = (f q - f (p.1, q.2)) + (f (p.1, q.2) - f p) := by
      grind
    rw [e3, e1', e2']
    show _ - (fx p * (q.1 - p.1) + fy p * (q.2 - p.2)) = _
    grind
```

把誤差改寫成兩項乘積的和：先用 `e3` 拆兩段，代入兩次均值定理，再展開內積整理。`e1'` 這行用型別標註把 `e1` 重新寫成更清楚的形狀（`(q.1, q.2)` 就是 `q`，Lean 在定義上認得）。

```lean
  rw [hsplit]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  rw [abs_mul, abs_mul]
  have hh : 0 ≤ half ε := le_of_lt (half_pos hε)
  have t1 := le_trans _ _ _ (mul_le_mul_right b1 (abs_nonneg _)) (mul_le_mul_left hd1 _ hh)
  have t2 := le_trans _ _ _ (mul_le_mul_right b2 (abs_nonneg _)) (mul_le_mul_left hd2 _ hh)
  have ts := add_le_add t1 t2
  rwa [← Ring.right_distrib, half_add] at ts
```

三角不等式後，每項 `≤ (ε/2) · |座標差| ≤ (ε/2) · boxDist(q,p)`（`hd1`、`hd2`：單一座標差 ≤ 方框距離），相加得 `ε · boxDist(q,p)`。

用法範例是 `fderiv_xy`：把第 155 章的 `grad_xy`（`∇(xy) = (y, x)`）和座標函數的連續性（`continuousAt_fst`、`continuousAt_snd`）餵給 C¹ 判準，就得到 `xy` 在每一點全微分。

### 定理：`Minilib.Point.fderiv_comp_curve`（曲線上的鏈式法則）

- **Lean 敘述**：

```lean
theorem fderiv_comp_curve {f : Point → Real} {γ : Real → Point} {t : Real} {g v : Point}
    (hf : HasFDerivAt f (γ t) g) (hγ : HasCurveDeriv γ t v) :
    HasDerivAt (fun s => f (γ s)) t (dot g v) := by
```

- **白話翻譯**：
  - `hf`：`f` 在點 `γ(t)` 全微分，梯度 `g`。
  - `hγ`：曲線 `γ` 在時間 `t` 的速度是 `v`。
  - 結論：一維函數 `s ↦ f(γ(s))` 在 `t` 的導數是 `g · v`，即 `(f∘γ)'(t) = ∇f(γ(t)) · γ'(t)`。

  直覺：沿著曲線走時，`f` 的變化率 = 「`f` 在各方向的變化率（梯度）」與「你走的方向和速度（速度向量）」的內積。

- **證明思路**：見數學背景「鏈式法則的想法」。令 `B = |v₁| + |v₂| + 2`（曲線的 Lipschitz 常數）、`G = |g₁| + |g₂| + 1`。
  1. 全微分取 `ε' = (ε/2)/B`，得 `δf`。
  2. 曲線局部 Lipschitz（`curve_lip`）：`dist(γ(s), γ(t)) ≤ B |s − t|`，得 `δl`。
  3. 曲線線性近似（`curve_lin`）取 `η = (ε/2)/G`，得 `δc`。
  4. 取 `δ = min(δl, δc, δf/B)`。則 `γ(s)` 離 `γ(t)` 不到 `B · δf/B = δf`，第 1 項誤差 `≤ (ε/2)/B · B|s−t| = (ε/2)|s−t|`；第 2 項 `≤ (|g₁|+|g₂|)·η·|s−t| ≤ G·η·|s−t| = (ε/2)|s−t|`。相加得 `ε|s−t|`。

- **Lean 證明逐段解說**：

```lean
  apply hasDerivAt_of_bound
  intro ε hε
  have hh := half_pos hε
  let B : Real := abs v.1 + abs v.2 + (1 + 1)
  let G : Real := abs g.1 + abs g.2 + 1
```

`apply hasDerivAt_of_bound` 把「導數是 `g·v`」換成「線性誤差界」的形式，之後只需估計 `|f(γ(s)) − f(γ(t)) − (g·v)(s − t)| ≤ ε|s − t|`。用 `let` 定義常數 `B`、`G`。

```lean
  obtain ⟨δf, hδf, hbf⟩ := hf (half ε / B) (div_pos hh hB)
  obtain ⟨δl, hδl, hl⟩ := curve_lip hγ
  obtain ⟨δc, hδc, hc⟩ := curve_lin hγ g (div_pos hh hG)
  refine ⟨min (min δl δc) (δf / B), lt_min (lt_min hδl hδc) (div_pos hδf hB), fun s hs => ?_⟩
```

第 1～4 步：取出三個 `δ`，再取最小值。

```lean
  have hnear : boxDist (γ s) (γ t) < δf := by
    have h1 := mul_lt_mul_left hsf hB
    rw [mul_comm B (δf / B), div_mul_cancel _ _ (Ne.symm hB.right)] at h1
    exact lt_of_le_of_lt hlip h1
```

`γ(s)` 夠靠近 `γ(t)`：`dist ≤ B|s−t| < B · (δf/B) = δf`。

```lean
  have hR : abs (f (γ s) - f (γ t) - dot g (subP (γ s) (γ t))) ≤ half ε * abs (s - t) := by
    refine le_trans _ _ _ (hbf (γ s) hnear) ?_
    have h1 := mul_le_mul_left hlip (half ε / B) (le_of_lt (div_pos hh hB))
    rwa [← mul_assoc, div_mul_cancel _ _ (Ne.symm hB.right)] at h1
  have hS : abs (dot g (subP (γ s) (γ t)) - dot g v * (s - t)) ≤ half ε * abs (s - t) := by
    …（省略）
```

`hR` 是第 1 項（全微分誤差）的估計，`hS` 是第 2 項（曲線線性近似誤差）的估計，各 `≤ (ε/2)|s − t|`。

```lean
  have e : f (γ s) - f (γ t) - dot g v * (s - t)
      = (f (γ s) - f (γ t) - dot g (subP (γ s) (γ t)))
        + (dot g (subP (γ s) (γ t)) - dot g v * (s - t)) := by
    grind
  show abs (f (γ s) - f (γ t) - dot g v * (s - t)) ≤ ε * abs (s - t)
  rw [e]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  have ts := add_le_add hR hS
  rwa [← Ring.right_distrib, half_add] at ts
```

把總誤差拆成兩項（中間加減 `g·(γ(s) − γ(t))`），三角不等式，兩個估計相加，`ε/2 + ε/2 = ε`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `abs_div_le` | `|A| ≤ c|t|`、`t ≠ 0` ⇒ `|A/t| ≤ c` | 兩邊乘 `|1/t|` 後化簡 |
| `div_sub_eq` | `A/t − d = (A − d t)/t` | 展開除法為乘倒數再化簡 |
| `hasDerivAt_of_bound` | 線性誤差界 `≤ ε|x−a|` ⇒ `φ'(a) = d` | 取 `ε/2` 的界，差商誤差 `≤ ε/2 < ε` |
| `bound_of_hasDerivAt` | `φ'(a) = d` ⇒ 線性誤差界 | 分 `x = a`（兩邊為 0）與 `x ≠ a`（差商不等式乘回 `|x−a|`） |
| `mvt_between` | 不限大小順序的均值定理，`c` 滿足 `|c−x| ≤ |y−x|` | 分 `x = y`、`x < y`、`y < x` 三種情形，後兩種用 `mvt_mul` |
| `boxDist_nonneg` | 方框距離非負 | `|·| ≥ 0` 且 `≤ max` |
| `abs_dot_le` | `|g·(q−p)| ≤ (|g₁|+|g₂|)·boxDist(q,p)` | 三角不等式，每個座標差 ≤ `max` |
| `boxDist_x`、`boxDist_y` | 只動一個座標時方框距離就是該座標差的絕對值 | 另一項是 `|0| = 0`，`max_eq_left/right` |
| `fderiv_partialX`、`fderiv_partialY` | 全微分 ⇒ 偏導數分別是 `g₁`、`g₂` | 在全微分定義中取 `q = (x, p.2)`（或 `(p.1, y)`），用 `hasDerivAt_of_bound` |
| `fderiv_grad` | 全微分 ⇒ 梯度存在且等於 `g` | 合併上兩條 |
| `fderiv_const` | 常數函數的全微分是 `0` | 誤差恆為 0，取 `δ = 1` |
| `fderiv_fst`、`fderiv_snd` | 座標函數的全微分是 `(1,0)`、`(0,1)` | 誤差恆為 0，取 `δ = 1` |
| `fderiv_add` | `f + h` 的全微分是 `a + b` | 各取 `ε/2`，誤差拆兩項相加 |
| `fderiv_const_mul` | `c·f` 的全微分是 `c·a` | 取 `ε/(|c|+1)`，再用 `|c| ≤ |c|+1` |
| `continuousAt_le` | 連續性的 `≤` 版本，含 `q = p` | 分 `q = p` 與 `q ≠ p` |
| `abs_sub_self_lt'` | `|a − a| < r`（`r > 0`） | 第 4 章 `abs_sub_self_lt` |
| `continuousAt_fst`、`continuousAt_snd` | 座標函數在方框距離下連續 | 由 `fderiv_continuousAt` |
| `fderiv_xy` | 例：`xy` 的全微分是 `(y, x)` | C¹ 判準配上 `grad_xy` |
| `lip_of_hasDerivAt` | 一維可微 ⇒ 局部 `|φ s − φ t| ≤ (|d|+1)|s−t|` | `bound_of_hasDerivAt` 取 `ε = 1`，加上線性部分 |
| `curve_lip` | 可微曲線局部 Lipschitz：`boxDist(γs, γt) ≤ (|v₁|+|v₂|+2)|s−t|` | 兩分量各用 `lip_of_hasDerivAt`，取 `max` |
| `curve_lin` | `|g·(γs − γt) − (g·v)(s−t)| ≤ (|g₁|+|g₂|)·η·|s−t|` | 兩分量各用 `bound_of_hasDerivAt`，乘上 `|gᵢ|` 相加 |

## 本章值得注意的 Lean 寫法

- **`cases em (x = a) with | inl he => … | inr hne => …`**：`em` 是 Lean core 的排中律 `Classical.em : p ∨ ¬p`，這裡用來分「`x = a`」與「`x ≠ a`」兩種情形。
- **具名引數 `(x := p.1) (y := q.1)`**：呼叫 `mvt_between` 時指定隱式參數；因為要證的等式形狀複雜，Lean 不容易自動推出這些值。
- **`fun q _ hq => …`**：底線 `_` 表示這個參數（這裡是 `q ≠ p`）用不到，不需命名。
- **`let B : Real := …`**：證明內的區域定義；後面的 `have`、`rw` 可以直接使用 `B`，而 Lean 在需要時會把它展開。
- **`le_trans _ _ _ h1 h2`**：本庫的 `le_trans` 把三個點都寫成明確參數，所以要用三個 `_` 讓 Lean 自己推。
- **`have e1' : … := e1`**：用型別標註把同一個證明「換個寫法」重新陳述，只要兩個敘述在定義上相等 Lean 就接受。
- **`rwa [← Ring.right_distrib, half_add] at ts`**：反向改寫 `(a + b)c ← ac + bc` 合併同類項，再用 `half_add`（`ε/2 + ε/2 = ε`），最後 `assumption` 結束。這是本章估計類證明的標準收尾。

## 小結

本章用「誤差 ≤ ε·距離」定義了平面上的全微分，證明它蘊含偏導數存在、連續，並具線性；接著用兩次均值定理證明 C¹ 判準，再用「全微分誤差 + 曲線線性近似誤差」的拆解證明了曲線上的鏈式法則。下一章 `LineIntegral`（第 157 章）用鏈式法則證明梯度場的線積分只看端點；`CExpDeriv`（第 167 章）也 `import` 了本章。
