# 第 177 章　Liouville：Cauchy 積分公式、Liouville 定理與代數基本定理的第二個證明

> 原始檔：`Minilib/Liouville.lean`（約 459 行）　依賴：`CMeanValue`（第 175 章）、`FTA`（第 176 章）　新增公理：無（檔頭註明「本層零公理」，用到的是實數完備性這類既有基礎）

## 本章重點

這一章是複分析系列的高潮，一口氣證明了三個經典結果：

1. **Cauchy 積分公式**（`cauchy_formula`）：整函數 `f` 在圓內任一點 `w` 的值，可以用圓周上的積分算出來：`∮ f(z)/(z − w) dz = 2πi·f(w)`。
2. **Liouville 定理**（`liouville`）：在整個複數平面上可微而且有界的函數，一定是常數。
3. **代數基本定理的第二個證明**（`fta_liouville`）：若多項式 `p` 沒有根，`1/p` 就是有界整函數，於是是常數，矛盾。

為了走到這裡，本章先補齊圓周積分的線性、**ML 估計**（積分的大小 ≤ 被積函數上界 × 路徑長），以及關鍵的 `J_const`：只要 `w` 在圓內，`∮ dz/(z − w)` 恆等於 `2πi`，不只圓心才成立。

## 數學背景

### 名詞先講清楚

- **整函數**（entire function）：在整個複數平面每一點都可微（複可微）的函數，例如多項式、`e^z`。本章用 `∀ z, HasCDerivAt f z (f' z)` 表示「`f` 在每點 `z` 都有複導數 `f' z`」。
- **圓周積分** `∮_{|z−a|=R} f(z) dz`：沿著圓心 `a`、半徑 `R` 的圓繞一圈積分。參數化 `z(t) = a + R·e^{it}`，`t` 從 `0` 到 `2π`，則 `dz = R·i·e^{it} dt`，所以 `∮ f dz = ∫₀^{2π} f(z(t))·z'(t) dt`。
- **ML 估計**：若在路徑上 `|f| ≤ M`、路徑長 `L`，則 `|∮ f dz| ≤ M·L`。這是估計積分大小最常用的工具。

### 從 `J(u)` 開始

令 `J(u) = ∮_{|z−a|=R} dz/(z − u)`。第 174 章（`CircleInt`）已經算出圓心的情況 `J(a) = 2πi`。我們想證明 `J(w) = 2πi` 對圓內所有 `w` 都成立。

課本常用「Cauchy 定理 + 形變路徑」來做，但本庫走了一條比較「土法煉鋼」卻完全初等的路：

- 先證 **`J(u + h) − J(u)` 很小，是 `|h|²` 等級**。關鍵是代數恆等式（記 `B = 1/(z−u)`、`A = 1/(z−u−h)`）
  `A = B + h·B² + h²·A·B²`。
  積分後：`∮ B = J(u)`；`∮ B² = 0`（因為 `B²` 有原函數 `−1/(z−u)`）；最後一項用 ML 估計，大小 `≤ 常數·|h|²`。
- 把從 `a` 到 `w` 的線段切成 `n` 段，每段長 `|h| = |w − a|/n`。每走一段誤差 `O(|h|²)`，`n` 段共 `n·O(|h|²) = O(|w−a|·|h|) = O(1/n)`。讓 `n → ∞`，誤差趨近 0，所以 `J(w) = J(a) = 2πi`。

（這和「導數為 0 的函數是常數」的證明很像：每一小步的變化是步長的平方，加總起來就消失了。）

### Cauchy 積分公式

令差商 `g(z) = (f(z) − f(w))/(z − w)`（`z = w` 時定義成 `f'(w)`）。第 175 章（`CMeanValue`）證明了 `g` 處處連續、在 `z ≠ w` 處可微；第 173 章（`CPrimitive`）則說這樣的函數有原函數 `F(z) = ∫_{[w,z]} g`。有原函數的函數沿封閉曲線積分為 0，所以

`0 = ∮ g = ∮ f(z)/(z−w) dz − f(w)·∮ dz/(z−w) = ∮ f(z)/(z−w) dz − f(w)·2πi`。

### Liouville 定理

取兩點 `z, w`，以 `w` 為圓心、很大的 `R` 為半徑畫圓。恆等式

`f(ζ)/(ζ−z) = f(ζ)/(ζ−w) + (z−w)·f(ζ)/((ζ−z)(ζ−w))`

積分並用 Cauchy 公式得到 `2πi·(f(z) − f(w)) = (z − w)·Q`，其中 `Q = ∮ f(ζ)/((ζ−z)(ζ−w)) dζ`。在圓上 `|f| ≤ M`、`|ζ − w| = R`、`|ζ − z| ≥ R/2`，ML 估計給出 `|Q|` 大約是 `M/R` 的等級。於是 `|f(z) − f(w)|·R ≤ 4M|z − w|` 對所有夠大的 `R` 成立——左邊隨 `R` 線性長大，右邊固定，只能 `|f(z) − f(w)| = 0`。

### 代數基本定理（第二個證明）

假設多項式 `p` 沒有根。第 176 章用過的兩件事：`|p|` 在大矩形上取得最小值，且離原點夠遠時 `|p|` 很大；合起來 `|p|` 有**全域最小值 `m > 0`**。所以 `|1/p| ≤ 1/m`，`1/p` 是有界整函數，由 Liouville 是常數，`p` 也是常數。但 `p` 次數 ≥ 1，離原點夠遠時 `|p|` 會超過 `|p(0)| + 1`，矛盾。

## 定義與符號

本章沒有新的 `def`，全部沿用前面章節的定義。最常出現的幾個（來自第 174 章 `CircleInt`、第 175 章 `CMeanValue`）：

```lean
noncomputable def circ (a : Complex) (r t : Real) : Complex := a + ofReal r * cis t

noncomputable def dcirc (r t : Real) : Complex := ofReal r * (I * cis t)

noncomputable def circInt (f : Complex → Complex) (a : Complex) (r : Real) : Complex :=
  ⟨integral (fun t => (f (circ a r t) * dcirc r t).re) 0 (pi + pi),
   integral (fun t => (f (circ a r t) * dcirc r t).im) 0 (pi + pi)⟩
```

- `circ a r t`：圓的參數化 `a + r·cis t`（`cis t = cos t + i sin t`）。
- `dcirc r t`：切向量 `r·i·cis t`，也就是 `circ` 對 `t` 的導數。
- `circInt f a r`：圓周積分。因為本庫的實積分 `integral` 只處理實值函數，所以把實部、虛部分開積分，再用 `⟨實部, 虛部⟩` 組回複數。
- `PCont φ t`：實參數、複數值函數 `φ` 在 `t` 連續（ε-δ 定義）。
- `dq f a d z`：差商，`z = a` 時取 `d`，否則取 `(f z − f a)/(z − a)`。
- `rhalf`：實數 `1/2`（第 169 章 `SegIntAlg`）。`Field.inv x` 就是 `1/x`。

另外檔案開頭有幾個小工具引理：`two_pi_pos`（`0 < 2π`）、`abs_dcirc`（`|dcirc r t| = |r|`）、`abs_circ_sub`（`|circ a r t − a| = |r|`）。

## 招牌定理精講

### 定理：`J_const`

- **Lean 敘述**：

```lean
theorem J_const {a w : Complex} {R : Real} (hR : 0 < R) (hw : abs (w - a) < R) :
    circInt (fun z => Field.inv (z - w)) a R = ofReal (pi + pi) * I := by
```

- **白話翻譯**：半徑 `R > 0`（`hR`），點 `w` 在圓內（`hw`：`|w − a| < R`），則 `∮_{|z−a|=R} 1/(z − w) dz = 2πi`。

- **證明思路**：
  1. 已知圓心情況 `J(a) = 2πi`，所以只要證 `|J(w) − J(a)| = 0`。
  2. 令 `d = R − |w − a| > 0`（`w` 到圓周的距離下界），`K = (1/(d/2))·(1/d²)·R`。
  3. 用「`x ≤ ε·C` 對所有 `ε > 0` ⇒ `x = 0`」（第 171 章的 `eq_zero_of_le_eps`）。給定 `ε`，取 `η = min(ε, d/2)`，再用阿基米德性質取 `n` 使 `|w − a| < n·η`，令 `h = (w − a)/n`，則 `|h| < η`。
  4. 對 `m = 0, 1, …, n` 歸納：`|J(a + m·h) − J(a)| ≤ m·(2·(|h|²·K·2π))`，每步用 `J_step`。
  5. `m = n` 時 `a + n·h = w`，右邊 `= 2·K·2π·|w−a|·|h| ≤ ε·C`。

- **Lean 證明逐段解說**：

第一步把目標的右邊換成 `J(a)`，並設好 `d`、`K`：

```lean
  rw [← circInt_inv_center a (fun e => hR.2 e.symm)]
  obtain ⟨d, hd⟩ : ∃ d, d = R - abs (w - a) := ⟨_, rfl⟩
  -- …（省略：hd0 : 0 < d 等）
  obtain ⟨K, hK⟩ : ∃ K, K = Field.inv (d * rhalf) * (Field.inv d * Field.inv d) * R := ⟨_, rfl⟩
```

`rw [← circInt_inv_center …]` 是「反向改寫」：把 `ofReal (pi + pi) * I` 換回 `circInt (fun z => Field.inv (z - a)) a R`。`obtain ⟨d, hd⟩ : ∃ d, d = … := ⟨_, rfl⟩` 是一個常見小技巧：替一個長算式取名字 `d`，並保留等式 `hd` 以便之後展開。

接著把目標化成「差的絕對值是 0」，並套用 `eq_zero_of_le_eps`：

```lean
  suffices habs : abs (circInt (fun z => Field.inv (z - w)) a R - circInt (fun z => Field.inv (z - a)) a R) = 0 by
    have := abs_eq_zero habs; grind
  refine eq_zero_of_le_eps (abs_nonneg _) (C := (1 + 1) * (K * (pi + pi)) * abs (w - a))
    (mul_nonneg (mul_nonneg (by grind) (mul_nonneg hK0 hpi)) hv0) fun ε hε => ?_
```

`suffices … by …` 的意思是「只要證明 `habs`，原目標就能由後面的 `by` 區塊推出」，於是目標換成 `habs`。

然後選 `η`、`n`、`h`：

```lean
  obtain ⟨η, hηd⟩ : ∃ η, η = LinearOrderedField.min ε (d * rhalf) := ⟨_, rfl⟩
  -- …（省略）
  obtain ⟨n, hn⟩ := archimedean (abs (w - a) * Field.inv η)
  -- …（省略：推出 |w − a| < n·η、n > 0）
  obtain ⟨h, hh⟩ : ∃ h, h = (w - a) * ofReal (Field.inv (natCast n)) := ⟨_, rfl⟩
```

`archimedean` 給一個自然數 `n` 大於 `|w − a|/η`。之後證出 `|h|·n = |w − a|`（`habs`）、`|h| < η`（`hhη`）、`2|h| ≤ d`（`hh2`，這是 `J_step` 需要的前提）。

核心是對步數 `m` 的歸納（`claim`）：

```lean
  have claim : ∀ m, m ≤ n → abs (circInt (fun z => Field.inv (z - (a + ofReal (natCast m) * h))) a R
      - circInt (fun z => Field.inv (z - a)) a R) ≤ natCast m * ((1 + 1) * ((abs h * abs h * K) * (pi + pi))) := by
    intro m; induction m with
    | zero => -- …（m = 0：兩邊都是 0）
    | succ m ih =>
      -- …（省略）
      have st := J_step (a := a) (u := a + ofReal (natCast m) * h) (h := h) hd0 hR hu hh2
      -- …（省略）
      have t := abs_add (… 第 m+1 點減第 m 點 …) (… 第 m 點減 a …)
      show _ ≤ (natCast m + 1) * _
      grind
```

`induction m with | zero => … | succ m ih => …` 是對自然數做數學歸納（見第 1 章）。歸納步驟要先確認第 `m` 個點 `a + m·h` 離圓周至少 `d`（`hu`），才能用 `J_step` 估計這一步；最後用三角不等式 `abs_add` 把「前 `m` 步誤差」與「第 `m+1` 步誤差」加起來，`grind` 完成線性不等式。

最後代入 `m = n`，把 `a + n·h` 化成 `w`、把 `n·|h|` 化成 `|w − a|`、再用 `|h| < η ≤ ε` 收尾：

```lean
  have hfin := claim n (Nat.le_refl n)
  rw [show a + ofReal (natCast n) * h = w by
    -- …（省略）
    ] at hfin
  have e1 : (natCast n : Real) * ((1 + 1) * ((abs h * abs h * K) * (pi + pi)))
      = (1 + 1) * (K * (pi + pi)) * (abs h * natCast n) * abs h := by grind
  rw [e1, habs] at hfin
  -- …（省略）
  grind
```

### 定理：`cauchy_formula`

- **Lean 敘述**：

```lean
theorem cauchy_formula {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) {a w : Complex} {R : Real}
    (hR : 0 < R) (hw : abs (w - a) < R) :
    circInt (fun z => f z * Field.inv (z - w)) a R = ofReal (pi + pi) * I * f w := by
```

- **白話翻譯**：`f` 是整函數，導數是 `f'`（`hd`）；圓心 `a`、半徑 `R > 0`；`w` 在圓內。則 `∮_{|z−a|=R} f(z)/(z − w) dz = 2πi·f(w)`。

- **證明思路**：差商 `g = dq f w (f' w)` 有原函數，所以 `∮ g = 0`；在圓周上 `g(z) = f(z)/(z−w) − f(w)/(z−w)`，拆開後第二項用 `J_const`。

- **Lean 證明逐段解說**：

```lean
  have nW : ∀ t, circ a R t ≠ w := fun t =>
    ne_of_dist (m := R - abs (w - a)) (by grind) (circ_dist hR t)
  have hc := dq_cont hd w
  have hdq : ∀ z, z ≠ w → HasCDerivAt (dq f w (f' w)) z (dq' f f' w z) := fun z hz => dq_deriv hd w _ hz
  have h0 := circInt_primitive (F := fun z => segInt (dq f w (f' w)) w z) (a := a) (r := R)
    (fun t => hasCDerivAt_prim hc hdq _) (fun t => pcont_comp (hc _) (pcont_of_curve (curve_circ a R t)))
```

- `nW`：圓周上的點都不等於 `w`。由 `circ_dist`（`R − |u − a| ≤ |circ a R t − u|`）知道距離至少 `R − |w − a| > 0`，再用 `ne_of_dist`。
- `hc`、`hdq`：差商連續、在 `z ≠ w` 可微（第 175 章）。
- `h0`：`F(z) = segInt g w z`（從 `w` 到 `z` 的線段積分）的導數就是 `g`（`hasCDerivAt_prim`，第 173 章），所以由 `circInt_primitive` 得 `∮ g = 0`。

接著把 `h0` 裡的 `∮ g` 拆開：

```lean
  rw [circInt_congr (g := fun z => f z * Field.inv (z - w) + (-f w) * Field.inv (z - w)) (fun t => by
      unfold dq; rw [ite_eq_right (nW t)]; grind),
    circInt_add (f := fun z => f z * Field.inv (z - w)) (g := fun z => (-f w) * Field.inv (z - w)) cF
      (fun t => pcont_cmul _ (cI t)),
    circInt_cmul (-f w) (f := fun z => Field.inv (z - w)) cI, J_const hR hw] at h0
  grind
```

- `circInt_congr`：兩個函數在圓周上相等，積分就相等。在圓周上 `z ≠ w`，所以 `dq` 的 `if` 走 `else` 分支（`ite_eq_right`）。
- `circInt_add`、`circInt_cmul`：積分的線性。
- `J_const hR hw`：把 `∮ 1/(z−w)` 換成 `2πi`。
- 此時 `h0` 是 `∮ f/(z−w) + (−f w)·2πi = 0`，`grind` 移項即得。

### 定理：`liouville`

- **Lean 敘述**：

```lean
theorem liouville {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) {M : Real}
    (hM : ∀ z, abs (f z) ≤ M) (z w : Complex) : f z = f w := by
```

- **白話翻譯**：`f` 是整函數（`hd`），而且 `|f| ≤ M` 處處成立（`hM`），則任兩點 `z`、`w` 的函數值相等，也就是 `f` 是常數。

- **證明思路**：證出 `key`：對所有 `R ≥ 2|z − w| + 1`，`|f(z) − f(w)|·R ≤ 4M|z − w|`。再用輔助引理 `zero_of_mul_le`（`X ≥ 0` 且 `X·R ≤ K` 對所有夠大的 `R` 成立 ⇒ `X = 0`）。

- **Lean 證明逐段解說**：

先準備圓周上的距離估計：

```lean
    have nZ : ∀ t, R * rhalf ≤ abs (circ w R t - z) := fun t => by
      have := circ_dist (a := w) (u := z) hR t; grind
```

因為 `|z − w| < R/2`，圓周上的點到 `z` 的距離至少 `R/2`。

兩次 Cauchy 公式，然後把 `Cz` 的被積函數用部分分式拆開：

```lean
    have Cz := cauchy_formula hd hR (show abs (z - w) < R by grind)
    have Cw := cauchy_formula hd hR (show abs (w - w) < R by rw [show w - w = 0 by grind, abs_zero]; exact hR)
    -- …（省略：連續性 cfc、cZ、cW、cQ）
    rw [circInt_congr (g := fun ζ => f ζ * Field.inv (ζ - w)
        + (z - w) * (f ζ * Field.inv (ζ - z) * Field.inv (ζ - w))) (fun t => by
          -- …（用 generalize 把 1/(ζ−z)、1/(ζ−w) 當成新變數 Z、W，再 grind）
          grind),
      circInt_add …, circInt_cmul (z - w) …, Cw] at Cz
```

`generalize Field.inv (circ w R t - z) = Z at i1 ⊢` 把複雜的倒數算式替換成新變數 `Z`（同時保留 `i1 : (ζ−z)·Z = 1`），讓 `grind` 只需要處理多項式等式。

ML 估計 `Q`：

```lean
    have ml := circInt_ML (g := fun ζ => f ζ * Field.inv (ζ - z) * Field.inv (ζ - w)) cQ
      (M := M * Field.inv (R * rhalf)) (fun t => by
        -- …（|f| ≤ M、|1/(ζ−z)| ≤ 1/(R/2)、|1/(ζ−w)|·R = 1）
        rw [e, hw1]; grind)
```

被積函數乘上 `dcirc` 之後的大小 `≤ M·(1/(R/2))`。

再把等式取絕對值、兩邊約掉 `2π`：

```lean
    have hq : ofReal (pi + pi) * I * (f z - f w)
        = (z - w) * circInt (fun ζ => f ζ * Field.inv (ζ - z) * Field.inv (ζ - w)) w R := by grind
    have ha := congrArg abs hq
    -- …（省略）
    have h4 : abs (f z - f w) ≤ (1 + 1) * (M * Field.inv (R * rhalf)) * abs (z - w) := by
      -- …（由 2π·X ≤ 2π·Y 推 X ≤ Y，用反證）
```

`congrArg abs hq` 的意思是：等式兩邊同時套用 `abs`，得到絕對值相等。`h4` 是「兩邊同除以 `2π`」，因為本庫沒有直接的消去引理，所以寫成：若 `X > Y` 則 `2πX > 2πY`（`mul_lt_mul_left`），矛盾。

最後兩行：

```lean
  have := zero_of_mul_le (abs_nonneg _) key
  have := abs_eq_zero this; grind
```

`|f z − f w| = 0` ⇒ `f z − f w = 0` ⇒ `f z = f w`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `sub_ne_of_ne` | `x ≠ u` ⇒ `x + (−u) ≠ 0` | 反證，`grind` |
| `two_pi_pos` | `0 < π + π` | 由 `pi_pos` 與 `grind` |
| `abs_dcirc`、`abs_circ_sub` | `|dcirc r t| = |r|`、`|circ a r t − a| = |r|` | 展開定義，`abs_mul`、`|i| = 1`、`|cis t| = 1` |
| `circInt_congr` | 被積函數在圓周上相等 ⇒ 積分相等 | 展開 `circInt` 後 `simp only [h]` |
| `circInt_add` | `∮ (f + g) = ∮ f + ∮ g`（需連續） | 實部、虛部分別用實積分的 `integral_add` |
| `circInt_cmul` | `∮ c·f = c·∮ f` | 把 `c·w` 的實虛部寫成 `c.re·w.re − c.im·w.im` 等，再用實積分線性 |
| `circInt_ML` | 若 `|g(circ)·dcirc| ≤ M`，則 `|∮ g| ≤ 2·(M·2π)` | 實部、虛部各自 `≤ M·2π`，再用 `|z| ≤ |re z| + |im z|`（所以比課本版本多一個因子 2） |
| `abs_inv_le` | `|x| ≥ m > 0` ⇒ `|1/x| ≤ 1/m` | 乘法單調性與 `|x|·|1/x| = 1` |
| `pcont_cmul`、`pcont_add'` | 連續函數的常數倍、和仍連續 | ε/2 論證，`min δ₁ δ₂` |
| `pcont_inv_sub` | `u` 不在圓周上 ⇒ `1/(circ − u)` 沿圓周連續 | 可微 ⇒ 連續，再與圓周曲線合成 |
| `circInt_inv_sq` | `∮ dz/(z − u)² = 0` | 原函數 `−1/(z − u)`，用 `circInt_primitive` |
| `circ_dist` | `R − |u − a| ≤ |circ a R t − u|` | 三角不等式 |
| `ne_of_dist` | `|z − u| ≥ m > 0` ⇒ `z ≠ u` | 反證 |
| `J_step` | `|J(u + h) − J(u)| ≤ 2·(|h|²·K·2π)`，前提 `|u − a| + d ≤ R`、`2|h| ≤ d` | 恆等式 `A = B + hB² + h²AB²`，`∮B² = 0`，最後一項用 ML |
| `zero_of_mul_le` | `X ≥ 0` 且 `∀ R ≥ R₀, X·R ≤ K` ⇒ `X = 0` | 反證：取 `R = (|K| + 1)/X + |R₀|` |
| `abs_two_pi_I` | `|2π·i| = 2π` | `abs_mul`、`|i| = 1` |
| `fta_liouville` | 次數 ≥ 1 的複係數多項式有根 | 見下方說明 |

### 補充：`fta_liouville` 的寫法

```lean
theorem fta_liouville {q : Poly Complex} {k : Complex} (hk : k ≠ 0) (hq : q ≠ []) :
    ∃ z, Poly.eval (q ++ [k]) z = 0 := by
```

本庫的多項式 `Poly` 是「係數串列，低次在前」（第 39 章 `Polynomial`），所以 `q ++ [k]` 表示最高次係數是 `k ≠ 0`，而 `q ≠ []` 保證次數至少 1。敘述與第 176 章的 `fta` 完全相同，只是證法不同。證明流程：

1. 反證，假設處處 `p(z) ≠ 0`（`hne`）。
2. `abs_eval_ge` 給出 `R`，使 `|z| ≥ R` 時 `|p(z)| ≥ |p(0)| + 1`；`exists_min_rect`（第 148 章 `EVT2`）給出 `|p|` 在正方形 `[−R, R]²` 上的最小值點 `⟨x, y⟩`。兩者合併成全域最小值 `hglob`。
3. `hd`：`1/p` 的導數（鏈鎖律 `hasCDerivAt_comp` + `hasCDerivAt_inv`），所以 `1/p` 是整函數；`abs_inv_le` 給出有界。
4. `liouville` 推出 `1/p` 是常數，`calc` 一段推出 `p(z) = p(0)` 對所有 `z`。
5. 代入 `z = R`（實數 `R` 當成複數）：`|p(0)| = |p(R)| ≥ |p(0)| + 1`，矛盾。

## 本章值得注意的 Lean 寫法

- **`attribute [local instance] Classical.propDecidable`**：讓「任何命題都可以 `if … then … else`」在本檔內生效。`dq` 的定義用到 `if z = a`，複數相等一般無法用演算法判定，所以需要古典邏輯。
- **`obtain ⟨d, hd⟩ : ∃ d, d = 算式 := ⟨_, rfl⟩`**：替長算式取名字並保留定義等式，比 `set` 更原始，但不需要額外函式庫。
- **`suffices h : P by …`**：先說「只要證 `P`」，並在 `by` 區塊裡示範 `P` 怎麼推出原目標；之後的目標變成 `P`。
- **`refine 引理 … fun ε hε => ?_`**：`?_` 是「留給之後證明的洞」，`refine` 會把它變成新目標。
- **`generalize 算式 = Z at h ⊢`**：把目標（`⊢`）與假設 `h` 中的某個算式換成新變數，讓 `grind` 把它當成一般未知數來處理。本章用它把 `1/(ζ − z)` 這類倒數變成符號，配合 `Z·(ζ−z) = 1` 證恆等式。
- **`rw [← 引理]`**：反方向改寫，把等式右邊換成左邊。
- **`rw [...] at h0`**：在假設 `h0` 裡改寫，而不是在目標裡。
- **`congrArg abs hq`**：由 `a = b` 得到 `abs a = abs b`。
- **具名參數 `(f := …) (g := …)`**：明確告訴 Lean 隱含參數 `f`、`g` 要填什麼，避免它猜錯（被積函數是 lambda 時，自動推斷常常失敗）。
- **`show 型別`**：把目標換成「定義上相等」的另一種寫法，方便後續 `rw` 或 `grind` 比對。
- **`calc`**：一連串等式 `a = b := … _ = c := …`，每一步各自給理由（見第 1 章）。
- **`refine ⟨?_, ?_, ?_, ?_⟩ <;> grind [LinearOrderedField.abs]`**：`<;>` 表示對前面產生的每個子目標都執行後面的 tactic；`grind [X]` 讓 `grind` 額外展開 `X` 的定義。

## 小結

本章用完全初等的方式（分段估計 + 阿基米德性質）證出 `J(w) = 2πi`，接著得到 Cauchy 積分公式、Liouville 定理，並給出代數基本定理的第二個證明。整個過程只用到圓周積分的線性與 ML 估計這兩項基本工具。接下來第 178 章（`MaxModulus`）直接 `import Minilib.Liouville`，用 Cauchy 積分公式推出平均值性質與最大模原理。
