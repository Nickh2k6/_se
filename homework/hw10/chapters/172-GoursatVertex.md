# 第 172 章　GoursatVertex：容許一個例外頂點的 Goursat 定理

> 原始檔：`Minilib/GoursatVertex.lean`（約 413 行）　依賴：`Goursat`（第 171 章）　新增公理：無（透過第 171 章間接用到實數完備性）

## 本章重點

第 171 章證明了：整函數沿三角形的積分為 0。本章把它推廣成**例外點版**：若 `g` 處處連續，而且**除了某一點 `e` 之外**處處複可微，那麼以 `e` 為一個頂點的任何三角形 `△(e, u, v)` 上，`∫ g dz = 0`（招牌定理 `tri_vertex`）。

為什麼需要這個推廣？下一章（第 173 章 `CPrimitive`）以及之後的圓周積分會用到形如 `g(z) = (f(z) − f(e)) / (z − e)` 的函數：它在 `z = e` 處只知道連續（補上適當的值），不知道可不可微。本章的結果正好讓我們對這種函數仍然能說「沿三角形積分為 0」。

本章的工具有三樣：**凸包**（`inHull`）與「避開例外點的 Goursat」（`goursat_avoid`）、**外積**（`cross`）給出的距離下界（`side1_far`、`side2_far`），以及**共線三角形**的直接計算（`tri_collinear`）。

## 數學背景

### 證明策略

令三角形為 `△(e, u, v)`，`e` 是「可能不可微」的那個頂點。

1. **若三點共線**（三角形退化成一條線段），沿三邊來回走，積分直接伸縮相消為 0。
2. **若不共線**，把三角形切成三塊：
   - 靠近 `e` 的小三角形 `△(e, mid(e,u), mid(v,e))`（邊長減半）；
   - 剩下的梯形 `mid(e,u), u, v, mid(v,e)` 再用對角線切成兩個「側三角形」。

   兩個側三角形**整塊**（包含內部）都離 `e` 有一段正距離，所以在它們之上 `g` 處處可微，套用 Goursat 得積分為 0。於是
   `∫_{△(e,u,v)} = ∫_{△(e, mid, mid)}`。
3. **重複第 2 步 `k` 次**：`∫_{△(e,u,v)} = ∫_{△(e, e + 2⁻ᵏ(u−e), e + 2⁻ᵏ(v−e))}`。
4. **小三角形的積分趨於 0**：`g` 在 `e` 附近連續所以有界（`|g| ≤ M`），小三角形周長是 `2⁻ᵏ·P`，用 ML 估計得 `|∫| ≤ 2M·2⁻ᵏ·P → 0`。

### 名詞

- **凸包**（convex hull）：三角形的凸包就是「三角形本身加上它的內部」。本章用**重心座標**的形式描述：`p` 在凸包內 ⇔ `p = a + s(b − a) + u(c − a)`，其中 `s, u ≥ 0`、`s + u ≤ 1`。
- **外積**（cross product，平面版）：`cross z w = Re z·Im w − Im z·Re w`。它的絕對值是 `z`、`w` 張成的平行四邊形面積；`cross z w = 0` ⇔ `z`、`w` 平行（共線）。另外 `|cross z w| ≤ |z|·|w|`。
- **為什麼側三角形離 `e` 很遠？** 把側三角形裡的點寫成 `p − e = α·U + β·V`（`U = u − e`、`V = v − e`），可以證明 `α ≥ 1/8` 或 `β ≥ 1/8` 至少一個成立。而
  `cross(V, αU + βV) = −α·cross(U, V)`、`cross(U, αU + βV) = β·cross(U, V)`，
  再用 `|cross z w| ≤ |z||w|`，就得到 `|D|/8 ≤ (|U| + |V| + 1)·|p − e|`，其中 `D = cross(U, V) ≠ 0`。所以 `|p − e|` 有一個不依賴 `p` 的正下界。

## 定義與符號

```lean
/-- `p` 在三角形 `T` 的凸包內。 -/
def inHull (T : Tri) (p : Complex) : Prop :=
  ∃ s u : Real, 0 ≤ s ∧ 0 ≤ u ∧ s + u ≤ 1 ∧ p = T.a + ofReal s * (T.b - T.a) + ofReal u * (T.c - T.a)
```

`inHull T p` 是一個命題：存在實數 `s, u`（非負、和不超過 1）使 `p = a + s(b − a) + u(c − a)`。`ofReal` 把實數轉成複數。

```lean
/-- 外積。 -/
noncomputable def cross (z w : Complex) : Real := z.re * w.im - z.im * w.re
```

平面外積，見上面的說明。

```lean
/-- `2⁻ᵏ`。 -/
noncomputable def qh : Nat → Real
  | 0 => 1
  | k + 1 => rhalf * qh k
```

`qh k = (1/2)ᵏ`，用遞迴定義（`rhalf` 是 `1/2`）。它和第 170 章的 `pw2 k = 2ᵏ` 互為倒數（`qh_pw`）。

本章另外沿用第 170 章的 `Tri`、`perim`、`sub1`～`sub4`、`pick`、`nest`，第 169 章的 `seg`、`mid`、`segInt`、`tri`、`segRe`、`segIm`。

## 招牌定理精講

### 定理：`Minilib.Complex.goursat_avoid`

- **Lean 敘述**：

```lean
theorem goursat_avoid {f f' : Complex → Complex} {e : Complex} (hf : CCont f)
    (hd : ∀ z, z ≠ e → HasCDerivAt f z (f' z)) (T : Tri) {ρ : Real} (hρ : 0 < ρ)
    (hT : ∀ p, inHull T p → ρ ≤ abs (p - e)) : triOf f T = 0 := by
```

- **白話翻譯**：
  - `hf`：`f` 處處連續；
  - `hd`：在 `e` 以外的每一點 `z`，`f` 複可微；
  - `hρ`、`hT`：三角形 `T` 的凸包裡每一點都離 `e` 至少 `ρ > 0`。

  結論：`f` 沿 `T` 的積分為 0。
- **證明思路**：第 171 章的 `goursat_core` 只要求 `f` 在套疊三角形的極限點 `z0` 可微。所以只需證 `z0 ≠ e`。反證：若 `z0 = e`，取 `N` 使 `4p_N < ρ`；套疊三角形 `△_N` 的頂點 `a_N` 在 `T` 的凸包內（子三角形的凸包包含在母三角形的凸包內），所以 `|a_N − e| ≥ ρ`；但 `z0` 的性質給出 `|a_N − z0| ≤ 4p_N < ρ`，矛盾。
- **Lean 證明逐段解說**：

```lean
  refine goursat_core hf T (fun z0 hz0 => hd z0 (fun he => ?_))
  obtain ⟨N, hN⟩ := perim_small hf T (c := 1 + 1 + 1 + 1) (by grind) hρ
  have h1 := hT _ (hull_nest f T N _ (hull_a _))
  have h2 := hz0 N
  rw [he] at h2
  grind
```

- 第一行：套用 `goursat_core`，對極限點 `z0` 用 `hd z0` 提供可微性，但 `hd` 要求 `z0 ≠ e`，也就是一個 `z0 = e → False` 的函數。`fun he => ?_` 留下的目標就是：在假設 `he : z0 = e` 下證 `False`。
- `perim_small` 取 `N` 使 `4·p_N < ρ`。
- `hull_a _`：頂點 `a` 一定在凸包內（取 `s = u = 0`）；`hull_nest`：`△_N` 凸包內的點也在 `T` 的凸包內。合起來 `h1 : ρ ≤ |a_N − e|`。
- `h2 : |a_N − z0| ≤ 4p_N`，`rw [he]` 把 `z0` 換成 `e`。三個不等式 `h1`、`h2`、`hN` 互相矛盾，`grind` 收尾。

`hull_nest` 本身是對 `n` 的遞迴證明，每一步用 `pick_cases`（`pick` 的結果一定是 `sub1`～`sub4` 之一）與 `hull_sub`（四個子三角形的凸包都在原三角形的凸包內，對每個子三角形明確寫出新的重心座標，例如 `sub4` 的座標是 `(½ − ½s, ½ − ½u)`）。

### 定理：`Minilib.Complex.side1_far`

- **Lean 敘述**：

```lean
theorem side1_far (e u v : Complex) (hD : cross (u - e) (v - e) ≠ 0) :
    ∃ ρ, 0 < ρ ∧ ∀ p, inHull ⟨mid e u, u, v⟩ p → ρ ≤ abs (p - e) := by
```

- **白話翻譯**：若 `e, u, v` 不共線（外積 `cross(u − e, v − e) ≠ 0`），那麼第一個側三角形 `△(mid(e,u), u, v)` 的凸包與 `e` 保持一段正距離 `ρ`。（`side2_far` 對第二個側三角形 `△(mid(e,u), v, mid(v,e))` 說同樣的事。）
- **證明思路**：
  1. 設 `D = |cross(U, V)| > 0`、`K = |U| + |V| + 1`。輔助引理 `rho_of` 給出 `ρ = D/(8K)`，只要證 `D/8 ≤ K·|p − e|`。
  2. 凸包中的點 `p = mid(e,u) + s(u − mid(e,u)) + w(v − mid(e,u))`，化簡得 `p − e = α·U + β·V`，其中 `α = ½ + ½s − ½w`、`β = w`。
  3. 輔助引理 `lower_bound`：若 `κ ≤ α·D` 或 `κ ≤ β·D`，則 `κ ≤ K·|αU + βV|`。
  4. 分情況：若 `w ≥ 1/4`，則 `β·D ≥ D/4 ≥ D/8`；若 `w ≤ 1/4`，則 `α ≥ ½ − 1/8 ≥ 1/8`，所以 `α·D ≥ D/8`。
- **Lean 證明逐段解說**：

```lean
  have hDp : 0 < LinearOrderedField.abs (cross (u - e) (v - e)) := abs_pos_of_ne hD
  obtain ⟨ρ, hρ, hρx⟩ := rho_of hDp (show 0 < abs (u - e) + abs (v - e) + 1 by
    have := abs_nonneg (u - e); have := abs_nonneg (v - e); grind)
  refine ⟨ρ, hρ, fun p ⟨s, w, hs, hw, hsw, hp⟩ => hρx _ ?_⟩
```

- `abs_pos_of_ne`：非零實數的絕對值為正，得 `D > 0`。
- `rho_of`：給 `D > 0`、`K > 0`，產生 `ρ > 0` 使得「`D·½·½·½ ≤ K·x` ⇒ `ρ ≤ x`」。
- `fun p ⟨s, w, hs, hw, hsw, hp⟩ => …`：在 λ 參數中直接用**匿名建構子樣式**拆開 `inHull` 的存在量詞，取得座標 `s, w` 與四個條件。剩下的目標是 `D/8 ≤ K·|p − e|`。

```lean
  have ep : p - e = ofReal (rhalf + rhalf * s - rhalf * w) * (u - e) + ofReal w * (v - e) := by
    rw [show rhalf + rhalf * s - rhalf * w = rhalf + rhalf * s + -(rhalf * w) from rfl]
    simp only at hp; subst hp; simp only [ofReal_add, ofReal_neg, ofReal_mul, mid_eq]; grind
  rw [ep]
  ...
  refine lower_bound (by grind) hw ?_
  generalize LinearOrderedField.abs (cross (u - e) (v - e)) = D at hDp ⊢
```

- `ep` 是第 2 步的代數化簡。`subst hp` 把 `p` 用它的公式取代；`simp only [ofReal_add, …, mid_eq]` 把 `ofReal` 拆開、中點展開成 `½x + ½y`，`grind` 驗證環恆等式。
- `lower_bound` 需要 `α ≥ 0`（`by grind`）、`β = w ≥ 0`（`hw`），留下「`D/8 ≤ αD` 或 `D/8 ≤ βD`」。
- `generalize … = D`：把那串長長的外積絕對值換成一個新變數 `D`，讓後續計算更乾淨。

```lean
  rcases le_total (rhalf * rhalf) w with h | h
  · right
    -- w ≥ 1/4 ⇒ β·D ≥ D/8
    ...
  · left
    -- `α = ½ + s/2 − w/2 ≥ ½ − 1/8 ≥ 1/8`
    ...
```

- 按 `w` 與 `1/4`（寫成 `rhalf * rhalf`）比大小分兩種情況，第一種選 `right`（證 `β` 那一邊），第二種選 `left`（證 `α` 那一邊）。每一邊都是一些 `rhalf` 的乘法不等式，最後由 `grind` 完成。

`lower_bound` 的證明本身也值得一看：用 `abs_cross_le` 與 `cross_lin`（外積對第二個變數是線性的）得到 `β·|D| ≤ |U|·|p − e|` 與 `α·|D| ≤ |V|·|p − e|`（用到 `cross U U = 0`、`cross V U = −cross U V`），再分兩種情況交給 `grind`。

### 定理：`Minilib.Complex.tri_vertex`

- **Lean 敘述**：

```lean
theorem tri_vertex {g g' : Complex → Complex} {e : Complex} (hc : CCont g)
    (hd : ∀ z, z ≠ e → HasCDerivAt g z (g' z)) (u v : Complex) : tri g e u v = 0 := by
```

- **白話翻譯**：`g` 處處連續（`hc`），在 `e` 以外處處複可微（`hd`）。則對任意 `u, v`，以 `e` 為頂點的三角形 `e → u → v → e` 上 `∫ g dz = 0`。
- **證明思路**：照「數學背景」的四步走：共線情況直接算；不共線時反覆切掉兩個側三角形，把三角形縮小到 `2⁻ᵏ` 倍；最後用 `g` 在 `e` 附近有界與 ML 估計證明積分 `≤ ε·2MP`。
- **Lean 證明逐段解說**：

**(a) 共線的情況。**

```lean
  by_cases hD : cross (u - e) (v - e) = 0
  · by_cases hu : u = e
    · subst hu; unfold tri; rw [segInt_self hc, segInt_rev hc u v]; grind
    · obtain ⟨lam, rfl⟩ := collinear_of_cross hu hD; exact tri_collinear hc e u lam
```

- 若 `u = e`：三角形是 `e → e → v → e`，`segInt_self` 說原地不動的線段積分是 0，`segInt_rev` 說反向走積分變號，於是剩 `∫_{e→v} + (−∫_{e→v}) = 0`。
- 若 `u ≠ e`：`collinear_of_cross` 說 `v = seg e u λ`（在直線 `eu` 上），然後 `tri_collinear` 直接給出答案。`tri_collinear` 的做法是 `segInt_line`：沿同一條直線的線段積分可以寫成一個實數原函數的差（`∫_{-(L+1)}^{y} − ∫_{-(L+1)}^{x}`，用第 169 章的變數代換 `integral_affine_prim`），三段加起來伸縮為 0。

**(b) 不共線：一步步縮小。**

```lean
  have step : ∀ k, tri g e u v = tri g e (seg e u (qh k)) (seg e v (qh k)) := by
    intro k; induction k with
    | zero => show _ = tri g e (seg e u 1) (seg e v 1); rw [seg_one, seg_one]
    | succ k ih =>
      have hDk : cross (seg e u (qh k) - e) (seg e v (qh k) - e) ≠ 0 := by
        rw [cross_scale]; …
      obtain ⟨ρ1, hρ1, f1⟩ := side1_far e (seg e u (qh k)) (seg e v (qh k)) hDk
      obtain ⟨ρ2, hρ2, f2⟩ := side2_far e (seg e u (qh k)) (seg e v (qh k)) hDk
      rw [ih, tri_decomp hc, goursat_avoid hc hd _ hρ1 f1, goursat_avoid hc hd _ hρ2 f2, mid_seg_left, mid_seg_right]
      show _ = tri g e (seg e u (rhalf * qh k)) (seg e v (rhalf * qh k)); grind
```

- `step k`：`△(e,u,v)` 的積分等於縮小 `2⁻ᵏ` 倍的 `△(e, e + 2⁻ᵏ(u−e), e + 2⁻ᵏ(v−e))` 的積分。用 `induction k with` 對 `k` 做歸納。
- `k = 0`：`qh 0 = 1`、`seg e u 1 = u`。
- `k → k + 1`：
  - `hDk`：縮小後的三角形仍不共線，因為 `cross_scale` 說外積變成 `qₖ²·cross(U, V)`，而 `qₖ² ≠ 0`。
  - 對縮小後的三角形取兩個側三角形的距離 `ρ1`、`ρ2`。
  - `tri_decomp`：`△(e,b,c) = △(e, mid(e,b), mid(c,e)) + 側三角形一 + 側三角形二`。
  - 兩次 `goursat_avoid` 把兩個側三角形的積分變成 0。
  - `mid_seg_left`、`mid_seg_right`：`mid(e, seg e u q) = seg e u (q/2)`，所以新的小三角形就是 `qh (k+1) = ½·qh k` 的版本。

**(c) 估計小三角形。**

```lean
  obtain ⟨δ, hδ, hcont⟩ := hc e 1 zero_lt_one
  obtain ⟨P, hP⟩ : ∃ P, P = abs (u - e) + abs (v - u) + abs (e - v) := ⟨_, rfl⟩
  ...
  obtain ⟨M, hM⟩ : ∃ M, M = abs (g e) + 1 := ⟨_, rfl⟩
  ...
  refine abs_eq_zero (eq_zero_of_le_eps (abs_nonneg _) (C := (1 + 1) * M * P)
    (mul_nonneg (mul_nonneg (by grind) hM0) hP0) fun ε hε => ?_)
  have h2P : 0 < (1 + 1) * P + 1 := by grind
  obtain ⟨k, hk⟩ := qh_small (lt_min hε (mul_pos hδ (inv_pos h2P)))
```

- `g` 在 `e` 連續，取 `ε = 1` 得 `δ`：`|z − e| < δ` ⇒ `|g z − g e| < 1`，所以 `|g z| ≤ |g e| + 1 = M`。
- `P` 是原三角形周長。用第 171 章的 `eq_zero_of_le_eps`，取 `C = 2MP`，只需對每個 `ε > 0` 證 `|∫| ≤ ε·2MP`。
- `qh_small` 取 `k` 使 `2⁻ᵏ < min(ε, δ/(2P + 1))`：一方面 `2⁻ᵏ ≤ ε`，另一方面 `2·2⁻ᵏ·P < δ`（`hqδ`）。

```lean
  obtain ⟨S, hS⟩ : ∃ S : Tri, S = ⟨e, seg e u (qh k), seg e v (qh k)⟩ := ⟨_, rfl⟩
  have hper : perim S = qh k * P := by …
  have hK : ∀ z, abs (z - S.a) ≤ (1 + 1) * perim S → abs (g z) ≤ M := fun z hz => by …
  …
  have b1 := edge_bound hc (z0 := e) (S := S) hK (u := e) (v := seg e u (qh k)) …
  have b2 := …
  have b3 := …
  rw [step k]
  unfold tri
  have t := abs_add3 …
  …
  grind
```

- `S` 是縮小後的小三角形，`hper`：它的周長是 `2⁻ᵏ·P`（每條邊都是原邊乘 `2⁻ᵏ`）。
- `hK`：小三角形附近（離 `e` 不超過 `2·周長 < δ`）`|g| ≤ M`。
- 三條邊各用第 171 章的 `edge_bound`（ML 估計），`rw [step k]` 把原積分換成小三角形的積分，`abs_add3` 加起來得 `|∫| ≤ 2M·2⁻ᵏP ≤ ε·2MP`，`grind` 收尾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `hull_a` | 頂點 `a` 在凸包內 | 取 `s = u = 0` |
| `hull_sub` | 四個中點子三角形的凸包都包含在原三角形的凸包內 | 對每個子三角形寫出新座標（例如 `sub1` 用 `(½s, ½u)`），用 `mid_eq` 與 `grind` 驗證 |
| `pick_cases` | `pick f T` 一定是 `sub1`～`sub4` 其中之一 | 展開 `pick`，逐層 `by_cases` |
| `hull_nest` | 套疊三角形 `△ₙ` 凸包內的點也在 `T` 的凸包內 | 對 `n` 遞迴，配合 `pick_cases`、`hull_sub` |
| `abs_cross_le` | `|cross z w| ≤ |z|·|w|` | 平方後用恆等式 `cross² + (內積)² = |z|²|w|²`（Lagrange 恆等式），`grind` |
| `cross_lin` | 外積對第二個變數線性：`cross z (αv₁ + βv₂) = α·cross z v₁ + β·cross z v₂` | 展開定義，`grind` |
| `lower_bound` | 若 `κ ≤ α|D|` 或 `κ ≤ β|D|`，則 `κ ≤ (|v₁| + |v₂| + 1)·|αv₁ + βv₂|` | 對 `v₁`、`v₂` 各用一次 `abs_cross_le` 與 `cross_lin` |
| `rho_of` | 由 `D > 0`、`K > 0` 構造 `ρ = D/(8K)`，使 `D/8 ≤ Kx ⇒ ρ ≤ x` | 反證 `x < ρ` 會導致 `Kx < D/8` |
| `rhalf_val` | `½ + ½ = 1`（`rhalf_add` 的別名） | 直接引用 |
| `side2_far` | 第二個側三角形 `△(mid(e,u), v, mid(v,e))` 離 `e` 有正距離 | 同 `side1_far`，座標為 `α = ½ − ½s − ½w`、`β = s + ½w`，按 `β ≥ 1/4` 與否分情況 |
| `segInt_line` | 沿直線 `t ↦ e + t(w − e)` 上兩點之間的線段積分 = 某個實原函數在兩端的差 | 線段重新參數化成 `(y − x)t + x`，套第 169 章 `integral_affine_prim`（變數代換） |
| `segInt_self` | `∫_{[e,e]} g = 0` | `segInt_line` 取 `x = y = 0` |
| `tri_collinear` | 共線三角形 `△(e, u, seg e u λ)` 上的積分為 0 | 三邊都用 `segInt_line`，伸縮相消 |
| `collinear_of_cross` | `u ≠ e` 且 `cross(u − e, v − e) = 0` ⇒ `v = seg e u λ`（取 `λ = ⟨U, V⟩/|U|²`） | 分別比較實部、虛部，利用外積為 0 的等式 |
| `qh_pos`、`qh_pw` | `2⁻ᵏ > 0`；`2⁻ᵏ·2ᵏ = 1` | 對 `k` 遞迴 |
| `qh_small` | 對任意 `η > 0`，存在 `k` 使 `2⁻ᵏ < η` | 阿基米德性質取 `k > 1/η`，配合 `k ≤ 2ᵏ`（第 170 章 `pw2_ge`） |
| `tri_decomp` | `△(e,b,c) = △(e, mid(e,b), mid(c,e)) + △(mid(e,b), b, c) + △(mid(e,b), c, mid(c,e))` | 中點切開邊（`segInt_split`）、反向邊抵消（`segInt_rev`），`grind` |
| `mid_seg_left`、`mid_seg_right` | `mid(e, seg e u q) = seg e u (q/2)`，另一邊同理 | `mid_eq` 展開後 `grind` |
| `cross_scale` | `cross(seg e u q − e, seg e v q − e) = q²·cross(u − e, v − e)` | `seg e u q − e = q(u − e)`，展開外積 |

## 本章值得注意的 Lean 寫法

- **在 λ 參數中解構存在量詞**：`fun p ⟨s, w, hs, hw, hsw, hp⟩ => …` 一次把 `inHull … p`（一個 `∃ s u, … ∧ … ∧ …`）拆成六個名字。這與 `obtain ⟨…⟩ := h` 等價，但寫在函數參數裡更精簡。
- **`rcases h with ⟨s, u, hs, hu, hsu, rfl⟩ | ⟨…⟩ | …`**：`hull_sub` 的假設是四個「或」，一次拆成四種情況，每種情況又拆開存在量詞，最後的 `rfl` 直接把 `p` 代換掉。
- **`<;>` 串接**：`rcases pick_cases … with e | e | e | e <;> rw […] at h` 對拆出來的四個目標都執行同一個 `rw`。
- **`induction k with | zero => … | succ k ih => …`**：與第 170 章用模式匹配寫遞迴證明不同，這裡在證明內部對 `k` 做歸納，`ih` 是歸納假設。
- **`generalize 式子 = D at h ⊢`**：把目標（`⊢`）與假設 `h` 中出現的某個式子換成一個新變數 `D`，之後就把它當成一般的實數處理，方便 `grind`。
- **`subst hp`**：`hp : p = 某式子` 時，把所有 `p` 換成那個式子並消掉 `p`。
- **`simp only at hp`（不帶引理）**：在本章常見於 `(⟨mid e u, u, v⟩ : Tri).a` 這種「結構欄位投影」的化簡，讓 `.a`、`.b` 直接算出對應的頂點。
- **`absurd h1 hq`**：已知 `h1 : P` 與 `hq : ¬P`，`absurd` 可以導出任何目標。
- **`Field.mul_eq_zero`**：`xy = 0 ⇒ x = 0 ∨ y = 0`，在 `hDk` 的證明中用來說明 `q²·D = 0` 只能是 `D = 0`。
- **`ext`**：複數相等只需實部、虛部分別相等；`segInt_self`、`tri_collinear` 最後都用 `exact ext (…) (…)`。
- **`grind [LinearOrderedField.abs]`**：給 `grind` 額外的定義去展開，例如 `segInt_line` 裡用 `|x| ≤ L` 推出 `x ≤ L` 和 `−L ≤ x`。

## 小結

本章證明了例外點版的 Goursat 定理 `tri_vertex`：只要 `g` 連續、在頂點 `e` 以外可微，三角形 `△(e,u,v)` 上的積分就是 0。關鍵技術是「凸包遠離例外點就能直接用 Goursat」（`goursat_avoid`）、用外積控制側三角形與 `e` 的距離（`side1_far`、`side2_far`），以及把三角形反覆縮小的 `step` 論證。第 173 章（`CPrimitive`）`import Minilib.GoursatVertex`，用 `tri_vertex` 建造原函數。
