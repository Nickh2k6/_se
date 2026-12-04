# 第 173 章　CPrimitive：原函數與閉折線上的 Cauchy 定理

> 原始檔：`Minilib/CPrimitive.lean`（約 73 行）　依賴：`GoursatVertex`（第 172 章）　新增公理：無（透過第 171 章間接用到實數完備性）

## 本章重點

這是一個短而關鍵的章節。它證明：若 `g` 處處連續、除了一點 `e` 之外處處複可微，那麼

- `G(z) = ∫_{[e, z]} g(ζ) dζ`（從 `e` 沿直線走到 `z` 的積分）處處複可微，而且 **`G' = g`**（招牌定理 `hasCDerivAt_prim`）。換句話說，`g` 有**原函數**。
- 因此 `g` 沿**任何閉折線**的積分都是 0（`cauchy_polygon`），這是 Cauchy 積分定理的折線版本。整函數是 `e` 隨便取的特例（`cauchy_polygon_entire`）。

這一章把第 170–172 章的 Goursat 系列成果「兌現」成好用的形式：之後只要能把曲線用折線逼近，就能說沿閉曲線積分為 0，第 174 章（`CircleInt`）的圓周積分就是這樣用它的。

## 數學背景

### 原函數

實數微積分裡，連續函數 `g` 一定有原函數 `G(x) = ∫ₐˣ g(t) dt`（微積分基本定理）。複數的情況不一樣：`G(z) = ∫ g` 要沿某條**路徑**走到 `z`，不同路徑可能給出不同答案，所以複函數不一定有原函數（典型反例是 `1/z`，沿單位圓繞一圈積分是 `2πi ≠ 0`）。

但若沿**任何三角形**積分都是 0，那就沒問題了：定義 `G(z) = ∫_{[e,z]} g`（固定從 `e` 直線走過去），則對任意 `z, w`，三角形 `e → z → w → e` 上的積分為 0 給出

```
∫_{[e,z]} g + ∫_{[z,w]} g + ∫_{[w,e]} g = 0
⇒ G(w) − G(z) = ∫_{[z,w]} g
```

（`∫_{[w,e]} = −∫_{[e,w]}`。）上一章的 `tri_vertex` 正好保證以 `e` 為頂點的三角形積分為 0。

### 為什麼 `G' = g`

要證 `G(w) − G(z) − g(z)(w − z)` 比 `|w − z|` 小得多：

```
G(w) − G(z) − g(z)(w − z) = ∫_{[z,w]} g(ζ) dζ − ∫_{[z,w]} g(z) dζ = ∫_{[z,w]} (g(ζ) − g(z)) dζ
```

當 `w` 很靠近 `z`，線段 `[z, w]` 上的每個 `ζ` 都靠近 `z`，`g` 的連續性給出 `|g(ζ) − g(z)| < ε`。用 ML 估計（第 169 章 `segInt_ML`，`|∫_{[a,b]} f| ≤ 2M|b − a|`）得

```
|G(w) − G(z) − g(z)(w − z)| ≤ 2ε·|w − z|
```

這就是可微的定義（多了常數 2 無妨）。

### 閉折線

**折線**（polygonal path）是一串點 `z₀ → z₁ → ⋯ → zₙ` 用線段依序連起來；**閉折線**是終點回到起點的折線。有了原函數 `G`，沿折線的積分等於 `G(終點) − G(起點)`（每段的差伸縮相消），閉折線就是 0。

## 定義與符號

本章沒有新定義，使用的主要定義來自第 168 章（`PathIntegral`）：

```lean
/-- 折線 `z₀ → z₁ → ⋯ → zₙ` 上的積分。 -/
noncomputable def polyInt (f : Complex → Complex) : List Complex → Complex
  | a :: b :: l => segInt f a b + polyInt f (b :: l)
  | _ => 0

/-- 折線的終點。 -/
def endpt : Complex → List Complex → Complex
  | a, [] => a
  | _, b :: l => endpt b l
```

- 折線用 Lean 的**串列**（`List Complex`）表示，`a :: l` 表示「第一個點是 `a`，後面接著串列 `l`」。
- `polyInt f (a :: b :: l)` = 第一段 `[a, b]` 的積分 + 從 `b` 開始的剩餘折線積分；只剩一個點或空串列時為 0。
- `endpt a l`：從 `a` 出發、依序經過 `l` 的點，最後停在哪裡。`endpt a l = a` 就是「閉折線」的條件。

## 招牌定理精講

### 定理：`Minilib.Complex.hasCDerivAt_prim`

- **Lean 敘述**：

```lean
theorem hasCDerivAt_prim {g g' : Complex → Complex} {e : Complex} (hc : CCont g)
    (hd : ∀ z, z ≠ e → HasCDerivAt g z (g' z)) (z : Complex) :
    HasCDerivAt (fun w => segInt g e w) z (g z) := by
```

- **白話翻譯**：
  - `hc`：`g` 處處連續；
  - `hd`：在 `e` 以外每一點，`g` 都複可微（導數 `g'` 本身在這裡不重要，只是需要「存在」）；
  - `z`：任意一點。

  結論：函數 `G(w) = ∫_{[e,w]} g` 在 `z` 複可微，導數是 `g(z)`。
- **證明思路**：如上面「為什麼 `G' = g`」：先用 `prim_diff` 把 `G(w) − G(z)` 換成 `∫_{[z,w]} g`，再減掉常數 `g(z)` 的積分 `g(z)(w − z)`，最後對 `g(ζ) − g(z)` 用 ML 估計。
- **Lean 證明逐段解說**：

```lean
  refine of_bound (K := 1 + 1) (by grind) fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := hc z ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
```

- `of_bound`（第 165 章 `ComplexRules`）：可微定義的變體，允許誤差界是 `K·ε·|w − z|` 而不只是 `ε·|w − z|`。這裡取 `K = 2`，正好吸收 ML 估計的因子 2。
- 用 `g` 在 `z` 的連續性取 `δ`：`|ζ − z| < δ ⇒ |g ζ − g z| < ε`，同一個 `δ` 就是可微定義要找的 `δ`。

```lean
  have hgz : CCont (fun ζ => g ζ + -g z) := ccont_add hc (ccont_const _)
  have e1 : segInt (fun ζ => g ζ + -g z) z w = segInt g z w - g z * (w - z) := by
    rw [segInt_add hc (ccont_const _), segInt_const]; grind
  rw [prim_diff hc hd z w, ← e1]
```

- `hgz`：`ζ ↦ g(ζ) − g(z)` 連續（連續函數加常數）。
- `e1`：`∫_{[z,w]} (g(ζ) − g(z)) dζ = ∫_{[z,w]} g − g(z)(w − z)`。用 `segInt_add`（第 170 章，積分可加）和 `segInt_const`（常數 `c` 的線段積分是 `c(b − a)`）。
- `rw [prim_diff hc hd z w, ← e1]`：目標中的 `G(w) − G(z)` 先換成 `∫_{[z,w]} g`，再整個換回 `∫_{[z,w]} (g(ζ) − g(z))`。現在目標是 `|∫_{[z,w]} (g − g z)| ≤ 2·ε·|w − z|`。

```lean
  have := segInt_ML hgz z w (M := ε) (fun t h0 h1 => by
    have hs : abs (seg z w t - z) ≤ abs (w - z) := by
      rw [show seg z w t - z = ofReal t * (w - z) by unfold seg; grind, abs_mul, abs_ofReal, abs_of_nonneg h0]
      have := mul_le_mul_right h1 (abs_nonneg (w - z)); grind
    exact le_of_lt (by rw [show g (seg z w t) + -g z = g (seg z w t) - g z by grind]
                       exact hb _ (lt_of_le_of_lt hs hw)))
  grind
```

- `segInt_ML` 取上界 `M = ε`，需要驗證：對 `t ∈ [0, 1]`，線段上的點 `seg z w t` 滿足 `|g(seg z w t) − g(z)| ≤ ε`。
  - `hs`：線段上的點離 `z` 不超過 `|w − z|`，因為 `seg z w t − z = t(w − z)` 且 `0 ≤ t ≤ 1`。
  - 再加上 `|w − z| < δ`（`hw`），用連續性 `hb` 得到 `< ε`，`le_of_lt` 轉成 `≤`。
- 最後 `grind` 把 ML 估計的結果 `≤ 2·ε·|w − z|` 對上目標。

### 定理：`Minilib.Complex.cauchy_polygon`

- **Lean 敘述**：

```lean
theorem cauchy_polygon {g g' : Complex → Complex} {e : Complex} (hc : CCont g)
    (hd : ∀ z, z ≠ e → HasCDerivAt g z (g' z)) (l : List Complex) (a : Complex) (hcl : endpt a l = a) :
    polyInt g (a :: l) = 0 :=
```

- **白話翻譯**：`g` 連續、在 `e` 以外可微。對任何從 `a` 出發、依序經過 `l` 中各點、最後回到 `a` 的閉折線（`hcl`），沿它的積分為 0。
- **證明思路**：`g` 有原函數 `G`（`hasCDerivAt_prim`），而第 168 章的 `polyInt_closed` 說「有原函數 ⇒ 沿閉折線積分為 0」。
- **Lean 證明逐段解說**：

```lean
  polyInt_closed (fun z => hasCDerivAt_prim hc hd z) hc l a hcl
```

一行的項模式證明：把「每一點都有 `G' = g`」（`fun z => hasCDerivAt_prim hc hd z`）、`g` 的連續性、以及閉合條件 `hcl` 交給 `polyInt_closed`。`polyInt_closed` 內部又是用 `polyInt_primitive`（折線積分 = `G(終點) − G(起點)`）加上 `endpt a l = a`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `ccont_const` | 常數函數連續 | 常數的導數是 0，再用 `ccont_of_deriv` |
| `segInt_const` | `∫_{[a,b]} c dz = c·(b − a)` | `c·z` 是原函數，用路徑積分基本定理 `segInt_primitive` |
| `prim_diff` | `G(w) − G(z) = ∫_{[z,w]} g`，其中 `G(z) = ∫_{[e,z]} g` | 對三角形 `△(e, z, w)` 用 `tri_vertex`，再用 `segInt_rev` 翻轉 `[w, e]` |
| `cauchy_polygon_entire` | 整函數沿任何閉折線的積分為 0 | `cauchy_polygon` 取例外點 `e := 0`，例外條件用 `fun z _ => hd z` 忽略 |

`prim_diff` 的證明很短，值得貼出來：

```lean
theorem prim_diff {g g' : Complex → Complex} {e : Complex} (hc : CCont g)
    (hd : ∀ z, z ≠ e → HasCDerivAt g z (g' z)) (z w : Complex) :
    segInt g e w - segInt g e z = segInt g z w := by
  have h := tri_vertex hc hd z w
  unfold tri at h
  rw [segInt_rev hc e w] at h
  grind
```

`h` 一開始是 `tri g e z w = 0`；`unfold tri` 展開成 `∫_{[e,z]} + ∫_{[z,w]} + ∫_{[w,e]} = 0`；`segInt_rev` 把 `∫_{[w,e]}` 改成 `−∫_{[e,w]}`；剩下是一條線性等式，`grind` 移項即得。

## 本章值得注意的 Lean 寫法

- **項模式證明**：`cauchy_polygon`、`cauchy_polygon_entire`、`ccont_const` 都沒有 `by`，直接寫出一個函數呼叫作為證明。這通常代表「本定理只是某個已知定理的特例」。
- **具名引數 `(K := 1 + 1)`、`(M := ε)`、`(e := 0)`、`(F := fun z => c * z)`**：直接指定隱式參數，告訴 Lean 我們要用哪個常數或哪個原函數。
- **`fun z _ => hd z`**：用底線 `_` 忽略「`z ≠ 0`」這個用不到的假設，因為整函數在每一點都可微。
- **`exact le_of_lt (by …)`**：在一個運算式的中間開一個 `by` 區塊來證明子命題，這在本章 `segInt_ML` 的參數裡出現。
- **串列 `List`**：`a :: l` 是串列的「頭接尾」寫法；`polyInt`、`endpt` 都是對串列做模式匹配的遞迴函式。

## 小結

本章用上一章的例外點版 Goursat（`tri_vertex`）證明了：連續且除一點外可微的函數有原函數 `G(z) = ∫_{[e,z]} g`（`hasCDerivAt_prim`），因此沿任何閉折線的積分為 0（`cauchy_polygon`、`cauchy_polygon_entire`）。第 174 章（`CircleInt`）`import Minilib.CPrimitive`，會把圓周用正多邊形逼近，從這裡出發算出沿圓周的積分。
