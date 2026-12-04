# 第 165 章　ComplexRules：複導數的運算法則——和、積、合成與多項式的全純性

> 原始檔：`Minilib/ComplexRules.lean`（約 160 行）　依賴：`ComplexDeriv`（第 158 章）、`PolyCalculus`（第 149 章）　新增公理：無（複數模長用到平方根，間接依賴第 12 章 `Real` 的完備性公理）

## 本章重點

第 158 章定義了「複可微」（`HasCDerivAt`），但只證了常數函數和恆等函數這種最基本的例子。這一章補上微積分課最常用的**求導法則**，全部是對複數函數：

- **和的法則** `hasCDerivAt_add`：`(f + g)' = f' + g'`；
- **積的法則** `hasCDerivAt_mul`：`(fg)' = f'g + fg'`；
- **合成法則（連鎖律）** `hasCDerivAt_comp`：`(f ∘ g)'(z) = f'(g z)·g'(z)`；
- 以及最後的成果 **`hasCDerivAt_eval`**：**任何複係數多項式處處複可微**（也就是「全純」），導數就是第 149 章定義的形式導數。

為了讓這些證明好寫，本章先準備了兩個工具：`of_bound`（誤差界可以多帶一個常數 K）和 `cderiv_lip`（可微點附近函數是 Lipschitz 的）。本章結果會被第 167 章（`CExpDeriv`，複指數函數的導數）與第 168 章（`PathIntegral`，路徑積分）直接使用，是本庫複分析路線（一直到 Goursat 定理、Liouville 定理、代數基本定理）的基礎建設。

## 數學背景

### 複可微的定義

第 158 章的定義是：

```lean
def HasCDerivAt (f : Complex → Complex) (z f' : Complex) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w, abs (w - z) < δ → abs (f w - f z - f' * (w - z)) ≤ ε * abs (w - z)
```

白話：「`f` 在 `z` 的導數是 `f'`」意思是，`f(w)` 和它的一次近似 `f(z) + f'·(w − z)` 的誤差，比 `|w − z|` 還要小得多——任意給一個比例 `ε`，只要 `w` 夠靠近 `z`，誤差就不超過 `ε·|w − z|`。這裡 `abs` 是複數的**模長**（modulus，`|a + bi| = √(a² + b²)`，就是複數平面上到原點的距離）。

這跟實數微積分的導數定義形式完全一樣，只是把實數換成複數、絕對值換成模長。所以大部分實數的求導法則證明可以照搬——前提是這些證明**只用到三角不等式和乘法性**（`|ab| = |a||b|`），而這兩個性質複數模長都有（第 62 章的 `abs_add`、`abs_mul`）。

### 工具一：誤差界多帶一個常數（`of_bound`）

證明積的法則時，誤差通常會估計成「`(某個常數 K) · ε · |w − z|`」而不是剛好 `ε · |w − z|`。照定義，我們得事先把 `ε` 換成 `ε/K` 去用假設，算式會很亂。`of_bound` 一次解決這件事：

> 只要對每個 `ε > 0` 都能讓誤差 `≤ K·ε·|w − z|`（K 是固定正數），就是可微。

證明：給定 `ε`，把假設用在 `ε/K` 上，誤差就 `≤ K·(ε/K)·|w − z| = ε·|w − z|`。

### 工具二：可微點附近是 Lipschitz 的（`cderiv_lip`）

若 `f` 在 `z` 有導數 `d`，則 `z` 附近

`|f(w) − f(z)| ≤ (|d| + 1)·|w − z|`。

證明：在定義裡取 `ε = 1`，得 `|f(w) − f(z) − d(w − z)| ≤ |w − z|`；再用三角不等式，`|f(w) − f(z)| ≤ |f(w) − f(z) − d(w−z)| + |d||w − z| ≤ (1 + |d|)|w − z|`。這說明「可微 ⇒ 附近的變化量被距離的常數倍控制」，在積與合成法則中都要用到。

### 積的法則：紙筆證明

關鍵是一條代數恆等式（記 `h = w − z`）：

`f(w)g(w) − f(z)g(z) − (f'g(z) + f(z)g')·h`
`= [f(w) − f(z) − f'h]·g(z) + f(z)·[g(w) − g(z) − g'h] + [f(w) − f(z)]·[g(w) − g(z)]`。

三項分別估計：
- 第一項 `≤ ε|h|·|g(z)|`（f 可微）；
- 第二項 `≤ |f(z)|·ε|h|`（g 可微）；
- 第三項 `≤ (|f'|+1)|h| · (|g'|+1)|h|`（兩次 Lipschitz），再加上「`|h| < ε`」就 `≤ (|f'|+1)(|g'|+1)·ε|h|`。

加起來 `≤ K·ε·|h|`，其中 `K = |g(z)| + |f(z)| + (|f'|+1)(|g'|+1)`，再用 `of_bound`。

### 合成法則：紙筆證明

同樣拆成兩項：

`f(g(w)) − f(g(z)) − f'·g'·h = [f(g(w)) − f(g(z)) − f'·(g(w) − g(z))] + f'·[g(w) − g(z) − g'·h]`。

- 第一項：把 f 在 `g(z)` 的可微性用在點 `g(w)` 上，得 `≤ ε·|g(w) − g(z)| ≤ ε·(|g'|+1)|h|`。但要先確定 `g(w)` 夠靠近 `g(z)`——這又是 Lipschitz 估計：`|g(w) − g(z)| ≤ (|g'|+1)|h|`，只要 `|h| < δ₁/(|g'|+1)` 就落在 f 的 δ₁ 範圍內。
- 第二項：`≤ |f'|·ε|h|`。

合計 `≤ ((|g'|+1) + |f'|)·ε·|h|`，再用 `of_bound`。

### 多項式的全純性

本庫的多項式（第 39 章）是係數串列：`[a₀, a₁, …]` 代表 `a₀ + a₁x + ⋯`。求值用遞迴（Horner 法）：

`eval (a :: p) x = a + x · eval p x`。

所以「多項式可微」可以對串列歸納：空串列是常數 0；`a :: p` 是「常數 `a`」加上「`x` 乘以多項式 `p`」，用和、積法則加上歸納假設就好。

## 定義與符號

本章沒有新的 `def`，沿用：
- `HasCDerivAt f z f'`（第 158 章）：`f` 在 `z` 複可微、導數為 `f'`（定義見上）。
- `abs : Complex → Real`（第 62 章）：`abs z = Real.sqrt (normSq z)`，複數模長。
- `Poly R`（第 39 章）：`abbrev Poly (R : Type) := List R`，係數串列；`Poly.eval` 是求值。
- `Poly.derivPoly`（第 149 章）：形式導數，

```lean
def derivPoly {R : Type} [CommRing R] : Poly R → Poly R
  | [] => []
  | _ :: p => add p ((0 : R) :: derivPoly p)
```

  意思是 `(a + x·p(x))' = p(x) + x·p'(x)`；`0 :: q` 這個串列代表多項式 `x·q(x)`。

## 招牌定理精講

### 定理：`Minilib.Complex.hasCDerivAt_mul`

- **Lean 敘述**：

```lean
theorem hasCDerivAt_mul {f g : Complex → Complex} {z df dg : Complex}
    (hf : HasCDerivAt f z df) (hg : HasCDerivAt g z dg) :
    HasCDerivAt (fun w => f w * g w) z (df * g z + f z * dg) := by
```

- **白話翻譯**：`f` 在 `z` 的導數是 `df`（`hf`），`g` 在 `z` 的導數是 `dg`（`hg`），那麼乘積函數 `w ↦ f(w)·g(w)` 在 `z` 的導數是 `df·g(z) + f(z)·dg`。這就是積的法則（萊布尼茲法則）。

- **證明思路**：見上面「積的法則：紙筆證明」——一條恆等式拆成三項，各自估計，常數合併成 K，套 `of_bound`。

- **Lean 證明逐段解說**：

第一段：準備常數 K 並套用 `of_bound`。

```lean
  have hK : 0 < abs (g z) + abs (f z) + (abs df + 1) * (abs dg + 1) := by
    have := abs_nonneg (g z); have := abs_nonneg (f z); have := abs_nonneg df; have := abs_nonneg dg
    have := mul_nonneg (abs_nonneg df) (abs_nonneg dg); grind
  refine of_bound hK fun ε hε => ?_
```

先證 `K > 0`（每項非負，`(|df|+1)(|dg|+1) ≥ 1`），然後把目標交給 `of_bound`：之後只需證明誤差 `≤ K·ε·|w − z|`。

第二段：取出四個 δ，取最小值。

```lean
  obtain ⟨δ1, h1, b1⟩ := hf ε hε
  obtain ⟨δ2, h2, b2⟩ := hg ε hε
  obtain ⟨δ3, h3, l3⟩ := cderiv_lip hf
  obtain ⟨δ4, h4, l4⟩ := cderiv_lip hg
  refine ⟨LinearOrderedField.min (LinearOrderedField.min δ1 δ2) (LinearOrderedField.min (LinearOrderedField.min δ3 δ4) ε),
    lt_min (lt_min h1 h2) (lt_min (lt_min h3 h4) hε), fun w hw => ?_⟩
```

- `δ1`、`δ2`：f、g 可微給的範圍；`δ3`、`δ4`：f、g 的 Lipschitz 估計成立的範圍。
- 另外還把 `ε` 本身也放進最小值，這樣就有 `|w − z| < ε`，用來處理第三項的「二次小量」。
- `lt_min`：兩個正數的最小值仍是正數。接下來五行 `hw1`～`hw5` 用 `min_le_left`、`min_le_right` 從「`|w − z| <` 最小值」拆出「`|w − z| <` 每一個」。

第三段：代數恆等式與三角不等式。

```lean
  have e : f w * g w - f z * g z - (df * g z + f z * dg) * (w - z)
      = (f w - f z - df * (w - z)) * g z + f z * (g w - g z - dg * (w - z)) + (f w - f z) * (g w - g z) := by grind
  rw [e]
  have t := abs_add3 ((f w - f z - df * (w - z)) * g z) (f z * (g w - g z - dg * (w - z))) ((f w - f z) * (g w - g z))
  rw [abs_mul, abs_mul, abs_mul] at t
```

- `e` 就是紙筆證明的恆等式，交給 `grind`（環恆等式）。
- `abs_add3`：本章的小引理，三項的三角不等式 `|a + b + c| ≤ |a| + |b| + |c|`。
- `abs_mul` 把每一項的模長拆成模長的乘積。

第四段：純實數的收尾。

```lean
  exact le_trans _ _ _ t (mul_rule_lin (abs_nonneg _) hw5 (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (by have := abs_nonneg df; grind) (by have := abs_nonneg dg; grind)
    (b1 w hw1) (b2 w hw2) (l3 w hw3) (l4 w hw4))
```

剩下的不等式已經是純實數的事，所以作者把它抽成獨立引理 `mul_rule_lin`：

```lean
theorem mul_rule_lin {e1 e2 a b gz fz hh ε P Q : Real} (hh0 : 0 ≤ hh) (hhε : hh < ε)
    (hb0 : 0 ≤ b) (hgz : 0 ≤ gz) (hfz : 0 ≤ fz) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (b1 : e1 ≤ ε * hh) (b2 : e2 ≤ ε * hh) (la : a ≤ P * hh) (lb : b ≤ Q * hh) :
    e1 * gz + fz * e2 + a * b ≤ (gz + fz + P * Q) * ε * hh := by
```

對照：`hh = |w − z|`，`e1`、`e2` 是兩個可微誤差，`a = |f(w) − f(z)|`、`b = |g(w) − g(z)|`，`P = |df| + 1`、`Q = |dg| + 1`。它的證明是把每個假設乘上適當的非負數（`mul_le_mul_right`），得到 `p1`～`p5`，最後 `grind` 做線性組合。把「複數的部分」和「實數不等式的部分」分開，是本章反覆使用的寫法。

### 定理：`Minilib.Complex.hasCDerivAt_comp`

- **Lean 敘述**：

```lean
theorem hasCDerivAt_comp {f g : Complex → Complex} {z df dg : Complex}
    (hf : HasCDerivAt f (g z) df) (hg : HasCDerivAt g z dg) :
    HasCDerivAt (fun w => f (g w)) z (df * dg) := by
```

- **白話翻譯**：`g` 在 `z` 的導數是 `dg`，`f` 在 `g(z)`（注意是在 `g z` 這一點！）的導數是 `df`，則合成函數 `w ↦ f(g(w))` 在 `z` 的導數是 `df·dg`。這就是連鎖律。

- **證明思路**：見上面「合成法則：紙筆證明」。

- **Lean 證明逐段解說**：

第一段：常數 `P = |dg| + 1`、`K = P + |df|`，套 `of_bound`，取出三個 δ。

```lean
  have hP : 0 < abs dg + 1 := by have := abs_nonneg dg; grind
  have hK : 0 < (abs dg + 1) + abs df := by have := abs_nonneg df; grind
  refine of_bound hK fun ε hε => ?_
  obtain ⟨δ1, h1, b1⟩ := hf ε hε
  obtain ⟨δ2, h2, b2⟩ := hg ε hε
  obtain ⟨δ3, h3, l3⟩ := cderiv_lip hg
  have hρ : 0 < δ1 * Field.inv (abs dg + 1) := mul_pos h1 (inv_pos hP)
  refine ⟨LinearOrderedField.min δ2 (LinearOrderedField.min δ3 (δ1 * Field.inv (abs dg + 1))),
    lt_min h2 (lt_min h3 hρ), fun w hw => ?_⟩
```

`δ` 取 `min(δ2, δ3, δ1/P)`。第三個 `δ1/P` 是為了保證 `g(w)` 落在 f 的可微範圍內。

第二段：證明 `|g(w) − g(z)| < δ1`。

```lean
  have lu := l3 w hw3
  have hu : abs (g w - g z) < δ1 := by
    have m := mul_lt_mul_left hw4 hP
    have e : (abs dg + 1) * (δ1 * Field.inv (abs dg + 1)) = δ1 := by
      -- …（省略：用 P · (1/P) = 1 化簡）
    rw [e] at m
    exact lt_of_le_of_lt lu m
```

`lu`：Lipschitz 估計 `|g(w) − g(z)| ≤ P·|w − z|`。`m`：`P·|w − z| < P·(δ1/P) = δ1`。兩者串起來得 `hu`。

第三段：拆項、三角不等式、交給實數引理。

```lean
  have e : f (g w) - f (g z) - df * dg * (w - z)
      = (f (g w) - f (g z) - df * (g w - g z)) + df * (g w - g z - dg * (w - z)) := by grind
  rw [e]
  have t := abs_add (f (g w) - f (g z) - df * (g w - g z)) (df * (g w - g z - dg * (w - z)))
  rw [abs_mul] at t
  exact le_trans _ _ _ t (chain_lin hε (abs_nonneg _) (b1 (g w) hu) (b2 w hw2) lu)
```

- `b1 (g w) hu`：把 f 在 `g z` 的可微性用在點 `g w` 上——這正是需要 `hu` 的地方。
- `chain_lin` 是對應的純實數引理：由 `e1 ≤ ε·u`、`e2 ≤ ε·hh`、`u ≤ P·hh` 推出 `e1 + D·e2 ≤ (P + D)·ε·hh`（這裡 `u = |g(w) − g(z)|`、`D = |df|`）。

### 定理：`Minilib.Complex.hasCDerivAt_eval`

- **Lean 敘述**：

```lean
theorem hasCDerivAt_eval (p : Poly Complex) (z : Complex) :
    HasCDerivAt (fun w => Poly.eval p w) z (Poly.eval (Poly.derivPoly p) z) := by
```

- **白話翻譯**：`p` 是任意複係數多項式，`z` 是任意複數。結論：多項式函數 `w ↦ p(w)` 在 `z` 可微，導數是形式導數 `p'` 在 `z` 的值。因為對**每個** `z` 都成立，所以多項式是**全純函數**（holomorphic，在整個複數平面上處處複可微）。

- **證明思路**：對係數串列歸納。
  - 空串列：多項式是常數 0，導數 0。
  - `c :: p`：`(c :: p)(w) = c + w·p(w)`。由和法則、積法則：導數 `= 0 + (1·p(z) + z·p'(z))`。而形式導數 `derivPoly (c :: p) = add p (0 :: derivPoly p)`，求值後是 `p(z) + (0 + z·p'(z))`。兩者相等。

- **Lean 證明逐段解說**：

```lean
  induction p with
  | nil => exact hasCDerivAt_const 0 z
```

空多項式的值永遠是 0（`eval [] x = 0`），直接用第 158 章「常數函數的導數為 0」。這裡能直接 `exact`，是因為 `fun w => Poly.eval [] w` 和 `fun _ => 0` 在定義上相等，而 `derivPoly [] = []`、`eval [] z = 0`。

```lean
  | cons c p ih =>
    refine hasCDerivAt_congr (hasCDerivAt_add (hasCDerivAt_const c z) (hasCDerivAt_mul (hasCDerivAt_id z) ih)) ?_
    show _ = Poly.eval (Poly.add p ((0 : Complex) :: Poly.derivPoly p)) z
    rw [Poly.eval_add, Poly.eval_cons]; grind
```

- `hasCDerivAt_add (hasCDerivAt_const c z) (hasCDerivAt_mul (hasCDerivAt_id z) ih)`：組出函數 `w ↦ c + w·eval p w` 的導數 `0 + (1·eval p z + z·eval (derivPoly p) z)`。這個函數和 `w ↦ eval (c :: p) w` 定義上相等（`eval_cons` 是 `rfl`）。
- `hasCDerivAt_congr`：本章第一個小引理——同一個函數，導數值若相等就可以換寫法。剩下的目標 `?_` 是「兩個導數值相等」。
- `show` 把 `derivPoly (c :: p)` 展開成定義 `add p (0 :: derivPoly p)`。
- `Poly.eval_add`（求值對加法可分配）、`Poly.eval_cons` 展開後，`grind` 證明 `0 + (1·a + z·b) = a + (0 + z·b)`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `hasCDerivAt_congr` | 導數值相等就可以替換：`d = d'` 時 `HasCDerivAt f z d → HasCDerivAt f z d'` | `e ▸ h`（沿等式改寫） |
| `of_bound` | 誤差 `≤ K·ε·|w − z|`（K > 0 固定）也足以推出可微 | 把假設用在 `ε/K` 上，`K·(ε/K) = ε` |
| `cderiv_lip` | 可微點附近 `|f(w) − f(z)| ≤ (|f'| + 1)|w − z|` | 定義中取 `ε = 1`，加上三角不等式 |
| `abs_add3` | 三項三角不等式 `|a + b + c| ≤ |a| + |b| + |c|` | 用兩次 `abs_add`，`grind` |
| `hasCDerivAt_add` | 和的法則 `(f + g)' = f' + g'` | `of_bound` 取 `K = 1 + 1`，δ 取兩者最小值，三角不等式 |
| `mul_rule_lin` | 積法則收尾用的實數不等式 | 各假設乘上非負數後 `grind` |
| `hasCDerivAt_const_mul` | 常數倍 `(c·f)' = c·f'` | 積法則配常數函數導數 0，`grind` 化簡導數值 |
| `chain_lin` | 合成法則收尾用的實數不等式 | 兩次 `mul_le_mul_right` 後 `grind` |
| `hasCDerivAt_mul` | 積的法則 | 見精講 |
| `hasCDerivAt_comp` | 合成法則（連鎖律） | 見精講 |
| `hasCDerivAt_eval` | 多項式處處複可微，導數為形式導數 | 見精講 |

## 本章值得注意的 Lean 寫法

- **`e ▸ h`**（`hasCDerivAt_congr`）：三角形符號 `▸` 表示「用等式 `e : d = d'` 改寫 `h` 的型別」。`h : HasCDerivAt f z d`，改寫後就變成 `HasCDerivAt f z d'`。這是不用進入 tactic 模式的快速改寫。
- **定理直接寫成 `fun ε hε => by …`**（`of_bound`）：因為 `HasCDerivAt` 的定義本身就是 `∀ ε, 0 < ε → …`，所以證明它可以直接寫一個接收 `ε`、`hε` 的函式。
- **具名參數 `of_bound (K := 1 + 1) (by grind) …`**（`hasCDerivAt_add`）：`K` 在 `of_bound` 中是隱式參數（寫在 `{}` 裡），平常由 Lean 自動推斷；用 `(K := …)` 可以手動指定。
- **`LinearOrderedField.min` 與 `lt_min`、`min_le_left`、`min_le_right`**：多個 δ 取最小值是 ε-δ 證明的標準動作。`lt_min : 0 < a → 0 < b → 0 < min a b`；`min_le_left : min a b ≤ a`。巢狀的 `min` 要用 `le_trans` 一層層拆。
- **把實數不等式抽成獨立引理**（`mul_rule_lin`、`chain_lin`）：主定理裡有很多複數式子，直接 `grind` 會太複雜。把「已經只剩實數」的部分抽出來，參數用短名字（`e1`、`hh`、`P`…），讓 `grind` 只面對簡單的線性組合。
- **`induction p with | nil => … | cons c p ih => …`**：因為 `Poly R` 就是 `List R`（用 `abbrev` 定義，見第 39 章），可以直接對串列結構歸納。
- **`show _ = …`**：`_` 讓 Lean 保留等號左邊不變，只把右邊換成指定的（定義上相等的）寫法。

## 小結

本章把實數微積分裡熟悉的求導法則——和、常數倍、積、連鎖律——搬到複數上，證明關鍵只用到複數模長的三角不等式與乘法性；工具 `of_bound` 和 `cderiv_lip` 讓每個 ε-δ 證明都變得很短。最後用這些法則對係數串列歸納，得到「多項式是全純函數」。第 167 章（`CExpDeriv`）會用這些法則處理複指數函數，第 168 章（`PathIntegral`）則在路徑積分中使用複可微函數的這些性質。
