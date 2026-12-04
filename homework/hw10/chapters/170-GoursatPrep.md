# 第 170 章　GoursatPrep：Goursat 定理的準備工作

> 原始檔：`Minilib/GoursatPrep.lean`（約 265 行）　依賴：`SegIntAlg`（第 169 章）、`CExpDeriv`（第 167 章）　新增公理：無

## 本章重點

這一章替下一章的 **Goursat 定理**（「全純函數沿任何三角形的積分都是 0」）把零件備齊。具體來說，本章證明了三件事：

1. **線性函數沿三角形積分為 0**（`tri_linear`）：`∫_△ (p + q·z) dz = 0`，因為 `p + q·z` 有原函數 `p·z + q·z²/2`。
2. **中點四分後，每個子三角形的周長剛好是原來的一半**（`perim_sub1`～`perim_sub4`）。
3. **套疊三角形序列**（`nest`、`nest_spec`）：每次從四個子三角形裡挑一個「積分最大」的，得到 `△₀ ⊃ △₁ ⊃ △₂ ⊃ …`，並且 `|∫_{△₀}| ≤ 4ⁿ·|∫_{△ₙ}|`、`2ⁿ·周長(△ₙ) = 周長(△₀)`。

這些就是教科書上 Goursat 證明的「骨架」；真正把它們拼起來、用可微性估計 `∫_{△ₙ}` 的工作留到第 171 章（`Goursat`）。

## 數學背景

### 什麼是「沿三角形的積分」

複變函數裡的**路徑積分**（contour integral，沿一條曲線把 `f(z) dz` 加起來）在本庫中先定義在線段上（第 168 章 `PathIntegral`）：

- `seg a b t = a + t·(b − a)`，`t ∈ [0, 1]`，就是從 `a` 走到 `b` 的線段參數化。
- `segInt f a b = ∫₀¹ f(seg a b t)·(b − a) dt`，實部和虛部分開用實數積分算。

第 169 章（`SegIntAlg`）再把三段線段接起來，定義三角形 `a → b → c → a` 的積分：

```lean
noncomputable def tri (f : Complex → Complex) (a b c : Complex) : Complex :=
  segInt f a b + segInt f b c + segInt f c a
```

並證明了**四分公式** `tri_subdiv`：把三邊中點連起來，大三角形被切成四個小三角形，大三角形的積分 = 四個小三角形積分的和（內部的邊被正反各走一次，互相抵消）。

### Goursat 證明的大綱

Goursat 定理說：若 `f` 處處複可微（全純，holomorphic），則對任何三角形 `△`，`∫_△ f dz = 0`。經典證明如下：

1. 把 `△` 四分。四個小三角形積分加起來等於 `∫_△`，所以**至少有一個**小三角形 `△₁` 滿足 `|∫_{△₁}| ≥ |∫_△| / 4`（不然四個加起來還不到 `|∫_△|`）。
2. 對 `△₁` 重複，得到 `△₂, △₃, …`。歸納可得 `|∫_△| ≤ 4ⁿ |∫_{△ₙ}|`，而且周長每次減半：`周長(△ₙ) = 周長(△) / 2ⁿ`。
3. 這些三角形愈縮愈小，收斂到某一點 `z₀`。在 `z₀` 附近 `f(z) ≈ f(z₀) + f'(z₀)(z − z₀)`；**線性部分沿三角形積分是 0**，剩下的誤差項很小，可估計 `|∫_{△ₙ}| ≤ ε · 周長(△ₙ)²`（大致是這個量級）。
4. 合起來 `|∫_△| ≤ 4ⁿ · ε · 周長(△)² / 4ⁿ = ε · 周長(△)²`，`ε` 任意小，所以 `∫_△ = 0`。

本章負責第 1、2 步，以及第 3 步中的「線性部分積分為 0」與一些幾何距離估計（例如三角形邊上的點離頂點不遠）。

### 小例子：四分後周長減半

三角形頂點 `a, b, c`，中點 `m_ab = (a+b)/2` 等。左下角的子三角形 `a, m_ab, m_ca` 三邊分別是

- `m_ab − a = (b − a)/2`
- `m_ca − m_ab = (c − b)/2`
- `a − m_ca = (a − c)/2`

各是原來某一邊的一半，所以周長是一半。中間那個「倒過來」的子三角形 `m_bc, m_ca, m_ab` 三邊則是 `(a−b)/2, (b−c)/2, (c−a)/2`，方向相反但長度相同，周長也是一半。

## 定義與符號

### 三角形與周長

```lean
/-- 三角形（三個頂點）。 -/
structure Tri where
  a : Complex
  b : Complex
  c : Complex

/-- 周長。 -/
noncomputable def perim (T : Tri) : Real := abs (T.b - T.a) + abs (T.c - T.b) + abs (T.a - T.c)

noncomputable def triOf (f : Complex → Complex) (T : Tri) : Complex := tri f T.a T.b T.c
```

- `Tri` 是一個**結構**（structure，把幾個欄位打包成一個新型別），三個欄位 `a`、`b`、`c` 是三個複數頂點。寫 `⟨x, y, z⟩` 就能造出一個三角形，用 `T.a` 取欄位。
- `perim T`：三邊長 `|b − a| + |c − b| + |a − c|`，其中 `abs` 是複數的絕對值（模長）。
- `triOf f T`：只是把 `tri f a b c` 改寫成吃一個 `Tri` 的版本，方便後面對三角形序列操作。
- `noncomputable`：因為實數在本庫是用不可計算的方式建構的，牽涉實數運算的定義都要標這個（見第 1 章）。

### 四個子三角形

```lean
noncomputable def sub1 (T : Tri) : Tri := ⟨T.a, mid T.a T.b, mid T.c T.a⟩
noncomputable def sub2 (T : Tri) : Tri := ⟨mid T.a T.b, T.b, mid T.b T.c⟩
noncomputable def sub3 (T : Tri) : Tri := ⟨mid T.c T.a, mid T.b T.c, T.c⟩
noncomputable def sub4 (T : Tri) : Tri := ⟨mid T.b T.c, mid T.c T.a, mid T.a T.b⟩
```

`mid x y = seg x y rhalf`（第 169 章），也就是中點 `(x + y)/2`；`rhalf` 是實數 `1/2`（寫成 `Field.inv (1 + 1)`）。`sub1`～`sub3` 是三個角上的小三角形，`sub4` 是中間那個。頂點的排列順序刻意與 `tri_subdiv` 的四項對齊，因此 `triOf_subdiv` 可以直接由 `tri_subdiv` 得到。

### 挑選與套疊

```lean
/-- 選出 `4|∫| ≥ |∫_△|` 的子三角形。 -/
noncomputable def pick (f : Complex → Complex) (T : Tri) : Tri :=
  if abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub1 T)) then sub1 T
  else if abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub2 T)) then sub2 T
  else if abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub3 T)) then sub3 T
  else sub4 T

/-- 套疊序列 `△ₙ`。 -/
noncomputable def nest (f : Complex → Complex) (T : Tri) : Nat → Tri
  | 0 => T
  | n + 1 => pick f (nest f T n)

/-- `2ⁿ`（實數）。 -/
noncomputable def pw2 : Nat → Real
  | 0 => 1
  | n + 1 => (1 + 1) * pw2 n
```

- `pick f T`：依序檢查 `sub1`、`sub2`、`sub3`，第一個滿足 `|∫_△| ≤ 4·|∫_{子}|` 的就選它；三個都不行就選 `sub4`。注意這裡的 `if` 條件是一個命題（實數不等式），一般來說不能用程式「計算」真假，所以檔案開頭寫了 `attribute [local instance] Classical.propDecidable`，用古典邏輯讓任何命題都可以拿來當 `if` 條件。
- `nest f T n`：遞迴定義的序列，`△₀ = T`、`△ₙ₊₁ = pick f △ₙ`。
- `pw2 n`：實數的 `2ⁿ`。本庫沒有現成的實數次方，所以自己用遞迴寫一個。後面的 `4ⁿ` 就寫成 `pw2 n * pw2 n`。
- 數字 `4` 在原始碼裡寫成 `1 + 1 + 1 + 1`，`2` 寫成 `1 + 1`：本庫的實數只保證有 `0`、`1` 與加法，用這種寫法最直接，`grind` 也能處理。

## 招牌定理精講

### 定理：`Minilib.Complex.tri_linear`

- **Lean 敘述**：

```lean
theorem tri_linear (p q a b c : Complex) : tri (fun z => p + q * z) a b c = 0 := by
```

- **白話翻譯**：`p`、`q` 是任意複數常數，`a`、`b`、`c` 是三角形的三個頂點。定理說：線性函數 `f(z) = p + q·z` 沿三角形 `a → b → c → a` 的積分等於 0。
- **證明思路**：
  1. `F(w) = p·w + q·(w²/2)` 的複導數是 `p + q·w`，所以 `F` 是 `f` 的原函數（antiderivative，導數等於 `f` 的函數）。
  2. **路徑積分的基本定理**（第 168 章 `segInt_primitive`）：若 `F' = f` 且 `f` 連續，則 `∫_{[a,b]} f dz = F(b) − F(a)`。
  3. 三段加起來：`(F(b) − F(a)) + (F(c) − F(b)) + (F(a) − F(c)) = 0`，正好望遠鏡式抵消。
  4. 定理 2 需要 `f` 連續：`f` 本身也處處可微（導數是常數 `q`），而「可微 ⇒ 連續」就是本章的 `ccont_of_deriv`。
- **Lean 證明逐段解說**：

先看原函數那個輔助定理：

```lean
theorem hasCDerivAt_lin_prim (p q z : Complex) :
    HasCDerivAt (fun w => p * w + q * (half * (w * w))) z (p + q * z) := by
  have h := hasCDerivAt_add (hasCDerivAt_const_mul p (hasCDerivAt_id z))
    (hasCDerivAt_const_mul q (hasCDerivAt_const_mul half (hasCDerivAt_sq z)))
  refine hasCDerivAt_congr h ?_
  have := half_two
  have e : half * (z + z) = z := by
    rw [show half * (z + z) = half * (1 + 1) * z by grind, this, one_mul]
  rw [e]; grind
```

- `h` 用第 165 章（`ComplexRules`）的求導規則把導數「組裝」出來：`w ↦ w` 的導數是 1、`w ↦ w²` 的導數是 `z + z`、常數倍與加法規則。得到的導數形式是 `p·1 + q·(half·(z + z))` 之類的式子。
- `hasCDerivAt_congr h ?_`：意思是「導數值換成相等的另一個式子也成立」，留下一個目標：證明組裝出來的導數等於 `p + q * z`。
- `half` 是複數 `1/2`（第 167 章），`half_two : half * (1 + 1) = 1`。利用它證 `half * (z + z) = z`，最後 `grind` 收尾。

再看主定理：

```lean
theorem tri_linear (p q a b c : Complex) : tri (fun z => p + q * z) a b c = 0 := by
  have hd := fun z => hasCDerivAt_lin_prim p q z
  have hc := ccont_of_deriv (f' := fun z => q) (fun z =>
    hasCDerivAt_congr (hasCDerivAt_add (hasCDerivAt_const p z) (hasCDerivAt_const_mul q (hasCDerivAt_id z)))
      (by grind))
  unfold tri
  rw [segInt_primitive hd hc, segInt_primitive hd hc, segInt_primitive hd hc]; grind
```

- `hd`：對每個 `z`，`F` 在 `z` 的導數是 `p + q·z`（第 1 步）。
- `hc`：`f(z) = p + q·z` 是連續函數。做法是先證 `f` 在每點的導數是 `q`（常數 `p` 導數 0、`q·z` 導數 `q`，`0 + q·1 = q` 由 `grind` 確認），再用 `ccont_of_deriv` 得到連續（第 4 步）。`(f' := fun z => q)` 是**具名引數**寫法，直接指定隱式參數 `f'` 的值。
- `unfold tri` 把三角形積分展開成三段線段積分之和；三次 `rw [segInt_primitive hd hc]` 把每一段換成 `F(終點) − F(起點)`（第 2 步）。
- 最後剩下 `(F b − F a) + (F c − F b) + (F a − F c) = 0`，`grind` 做環運算就消掉了（第 3 步）。

### 定理：`Minilib.Complex.pick_spec`

- **Lean 敘述**：

```lean
theorem pick_spec {f : Complex → Complex} (hf : CCont f) (T : Tri) :
    abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (pick f T)) ∧ perim (pick f T) = rhalf * perim T ∧
      abs ((pick f T).a - T.a) ≤ perim T := by
```

- **白話翻譯**：`f` 是連續的複函數（`hf`），`T` 是任意三角形。被挑出來的子三角形 `pick f T` 同時滿足三件事：
  1. `|∫_T f| ≤ 4·|∫_{pick} f|`（積分至少有原來的四分之一）；
  2. 周長是原來的一半；
  3. 子三角形的頂點 `a` 離原三角形頂點 `a` 不超過原周長（這是給下一章證明「頂點序列是柯西序列」用的）。
- **證明思路**：照 `pick` 的 `if` 結構分情況。若前三個條件之一成立，直接就是那個子三角形，三件事都已有現成引理。若前三個都不成立，要證 `sub4` 滿足條件 1：用反證法，假設 `|∫_T| > 4|∫_{sub4}|`，再加上 `|∫_T| > 4|∫_{sub i}|`（i = 1, 2, 3），四式相加得 `4|∫_T| > 4(|∫_{sub1}| + … + |∫_{sub4}|) ≥ 4|∫_T|`（後一個不等號由四分公式與三角不等式），矛盾。
- **Lean 證明逐段解說**：

```lean
  obtain ⟨j1, j2, j3, j4⟩ := jump_le T
  unfold pick
  by_cases h1 : abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub1 T))
  · rw [ite_eq_left h1]; exact ⟨h1, perim_sub1 T, j1⟩
  rw [ite_eq_right h1]
```

- `jump_le T` 一次給出四個子三角形頂點跳動的估計，用 `obtain` 拆成 `j1`～`j4`。
- `unfold pick` 把 `pick` 展開成巢狀 `if`。
- `by_cases h1 : …` 分「條件成立／不成立」兩種情況（古典邏輯的排中律）。
- 成立時，`ite_eq_left h1` 把 `if h1 then sub1 T else …` 改寫成 `sub1 T`，再用 `⟨h1, perim_sub1 T, j1⟩` 一次給出三個結論。
- 不成立時，`ite_eq_right h1` 把 `if` 改寫成 `else` 分支，繼續往下。`sub2`、`sub3` 的情況完全一樣。

最後一種情況（前三個都不成立）：

```lean
  refine ⟨?_, perim_sub4 T, j4⟩
  have hs := triOf_subdiv hf T
  have t1 := abs_add (triOf f (sub1 T) + triOf f (sub2 T) + triOf f (sub3 T)) (triOf f (sub4 T))
  have t2 := abs_add (triOf f (sub1 T) + triOf f (sub2 T)) (triOf f (sub3 T))
  have t3 := abs_add (triOf f (sub1 T)) (triOf f (sub2 T))
  rw [← hs] at t1
  rcases le_total (abs (triOf f T)) ((1 + 1 + 1 + 1) * abs (triOf f (sub4 T))) with h | h
  · exact h
  · exfalso
    have n1 : ¬ abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub1 T)) := h1
    grind
```

- `refine ⟨?_, perim_sub4 T, j4⟩`：後兩個結論直接給，只留下「積分 ≥ 1/4」待證。
- `hs` 是四分公式；`t1`、`t2`、`t3` 是三次三角不等式 `|x + y| ≤ |x| + |y|`，合起來就是 `|∫_T| ≤ ∑ |∫_{sub i}|`。`rw [← hs] at t1` 把 `t1` 左邊的四項和換回 `triOf f T`。
- `le_total` 說任兩個實數一定可比大小，於是分兩種情況：若 `|∫_T| ≤ 4|∫_{sub4}|`，正是要證的；否則用 `exfalso`（把目標換成 `False`，即準備導出矛盾），把 `h1`、`h2`、`h3`、`h`、`t1`～`t3` 一起丟給 `grind`，它會把這些線性不等式加起來發現矛盾。
- `n1` 這行只是把 `h1` 用明確的型別重述一次，方便 `grind` 看到（`h1` 原本是 `by_cases` 產生的否定假設）。

### 定理：`Minilib.Complex.nest_spec`

- **Lean 敘述**：

```lean
theorem nest_spec {f : Complex → Complex} (hf : CCont f) (T : Tri) : ∀ n,
    abs (triOf f T) ≤ pw2 n * pw2 n * abs (triOf f (nest f T n)) ∧ pw2 n * perim (nest f T n) = perim T
```

- **白話翻譯**：對連續函數 `f` 與起始三角形 `T`，套疊序列的第 `n` 個三角形 `△ₙ = nest f T n` 滿足
  - `|∫_T f| ≤ 4ⁿ · |∫_{△ₙ} f|`（`4ⁿ` 寫成 `pw2 n * pw2 n`），
  - `2ⁿ · 周長(△ₙ) = 周長(T)`。
- **證明思路**：對 `n` 做數學歸納法。`n = 0` 時 `△₀ = T`、`2⁰ = 1`，兩式顯然。從 `n` 到 `n + 1`：由 `pick_spec`，`|∫_{△ₙ}| ≤ 4|∫_{△ₙ₊₁}|`，乘上 `4ⁿ` 後接到歸納假設，得 `|∫_T| ≤ 4ⁿ⁺¹|∫_{△ₙ₊₁}|`；周長則 `2ⁿ⁺¹ · (½ 周長(△ₙ)) = 2ⁿ 周長(△ₙ) = 周長(T)`。
- **Lean 證明逐段解說**：

這個定理是用**模式匹配**寫的遞迴證明（`| 0 => … | n + 1 => …`），在 `n + 1` 的情況裡呼叫 `nest_spec hf T n` 就是使用歸納假設。

```lean
  | 0 => by
    show abs (triOf f T) ≤ 1 * 1 * abs (triOf f T) ∧ 1 * perim T = perim T
    constructor <;> grind
```

- `show` 把目標換成定義展開後的樣子（`pw2 0 = 1`、`nest f T 0 = T`），兩者定義上相等，所以 `show` 可以直接接受。
- `constructor` 把 `∧` 拆成兩個目標，`<;> grind` 對兩個目標都跑 `grind`。

```lean
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := nest_spec hf T n
    obtain ⟨p1, p2, _⟩ := pick_spec hf (nest f T n)
    show _ ≤ (1 + 1) * pw2 n * ((1 + 1) * pw2 n) * abs (triOf f (pick f (nest f T n)))
      ∧ (1 + 1) * pw2 n * perim (pick f (nest f T n)) = perim T
    have hq := mul_nonneg (le_of_lt (pw2_pos n)) (le_of_lt (pw2_pos n))
    have m := mul_le_mul_right p1 hq
    have hr := rhalf_two
    constructor
    · grind
    · rw [p2]
      have e : (1 + 1) * pw2 n * (rhalf * perim (nest f T n)) = ((1 + 1) * rhalf) * (pw2 n * perim (nest f T n)) := by
        grind
      rw [e, hr, one_mul, ih2]
```

- `ih1`、`ih2`：歸納假設；`p1`、`p2`：`pick_spec` 給的「1/4 積分」與「周長減半」。
- `show` 把 `pw2 (n+1)` 與 `nest f T (n+1)` 展開成 `(1+1) * pw2 n` 與 `pick f (nest f T n)`。
- `hq`：`4ⁿ ≥ 0`；`m`：把 `p1` 兩邊同乘 `4ⁿ`。然後第一個目標交給 `grind`：它把 `ih1` 與 `m` 串起來。
- 第二個目標：`rw [p2]` 代入周長減半，`e` 是重新結合乘法的恆等式，接著用 `rhalf_two : (1 + 1) * rhalf = 1` 消掉 `2·½`，最後 `ih2` 收尾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `ccont_of_deriv` | 處處複可微的函數是連續函數 | 用 `cderiv_lip` 得 `|f w − f z| ≤ (|f'(z)| + 1)|w − z|`，再用 `small_mul` 選 `δ`，`grind` 收尾 |
| `segInt_add` | 線段積分對被積函數可加：`∫(f + g) = ∫f + ∫g` | 把實部、虛部的被積函數拆開，套用實數積分的 `integral_add` |
| `tri_add` | 三角形積分對被積函數可加 | 展開 `tri` 後用三次 `segInt_add` |
| `hasCDerivAt_lin_prim` | `p·w + q·(w²/2)` 的導數是 `p + q·z` | 用求導規則組裝，再用 `half_two` 化簡 |
| `triOf_subdiv` | `∫_T = ∫_{sub1} + ∫_{sub2} + ∫_{sub3} + ∫_{sub4}` | 直接就是第 169 章的 `tri_subdiv` |
| `mid_eq` | 中點 `mid x y = ½x + ½y` | 展開 `mid`、`seg`，配合 `ofReal_rhalf` 用 `grind` |
| `abs_half_mul` | `|½·z| = ½·|z|` | `abs_mul` 加上 `½ ≥ 0` |
| `abs_sub_swap'` | `|x − y| = |y − x|` | `x − y = −(y − x)` 再用 `abs_neg'` |
| `perim_of` | 若三角形三邊分別是 `½u₁, ½u₂, ½u₃`，則周長 = `½(|u₁| + |u₂| + |u₃|)` | 展開 `perim`、代入、`abs_half_mul` |
| `perim_sub1`～`perim_sub4` | 四個子三角形的周長都是原來的一半 | 用 `perim_of`，每條邊用 `mid_eq` 與 `grind` 驗證是原邊的一半；`sub4` 還要用 `abs_sub_swap'` 把方向翻回來 |
| `perim_nonneg` | 周長 `≥ 0` | 三個絕對值都非負，`grind` |
| `edges_le` | 每條邊長都不超過周長 | 同上 |
| `jump_le` | 四個子三角形的頂點 `a` 離原頂點 `a` 都不超過原周長 | `sub1` 的距離是 0；`sub2`、`sub3` 是半條邊；`sub4` 用三角不等式拆成兩個半邊 |
| `seg_near` | 若頂點 `u` 離 `T.a` 不超過周長、邊 `v − u` 長也不超過周長，則邊上任一點 `seg u v t` 離 `T.a` 不超過 `2·周長` | 三角不等式 `|u − a + t(v − u)| ≤ |u − a| + t|v − u|` 加上 `t ≤ 1` |
| `pw2_pos` | `2ⁿ > 0` | 對 `n` 遞迴 |
| `pw2_ge` | `n + 1 ≤ 2ⁿ` | 對 `n` 遞迴（下一章用它說明 `2ⁿ` 會趨於無窮） |
| `rhalf_two` | `2·½ = 1` | 由 `rhalf_add` 用 `grind` |
| `nest_jump` | 相鄰兩個套疊三角形的頂點 `a` 距離 `≤ 周長(△ₙ)`，且 `周長(△ₙ) = 2·周長(△ₙ₊₁)` | 直接由 `pick_spec` 取出，再用 `rhalf_two` 化簡 |

## 本章值得注意的 Lean 寫法

- **`structure Tri where …`**：定義一個有三個欄位的新型別。建構時用匿名建構子 `⟨x, y, z⟩`，取欄位用 `T.a`。像 `(sub1 T).a` 這種式子，Lean 能透過定義展開直接算出就是 `T.a`；`jump_le` 裡的 `unfold sub1 sub2 sub3 sub4; simp only` 就是在做這件事（`simp only` 不給任何引理時，只做「結構欄位投影」這類最基本的化簡）。
- **`attribute [local instance] Classical.propDecidable`**：讓「每個命題都可判定」成為本檔案內的型別類別實例，這樣 `if 實數不等式 then … else …` 才寫得出來。代價是 `pick` 只能是 `noncomputable` 的，但我們只需要拿它做證明，不需要真的執行。
- **`ite_eq_left h` / `ite_eq_right h`**：`ite` 是 `if-then-else` 的內部名稱。已知條件 `h` 成立時，`ite_eq_left h` 可以把整個 `if` 改寫成 `then` 分支；已知條件不成立時，用 `ite_eq_right` 改寫成 `else` 分支。
- **用模式匹配寫歸納證明**：`nest_spec`、`pw2_pos`、`pw2_ge` 都寫成 `| 0 => … | n + 1 => …`，在第二個分支中直接呼叫自己（`nest_spec hf T n`）當作歸納假設。Lean 會自動檢查遞迴是結構遞迴（`n` 變小），因此保證終止。
- **`show 目標`**：當目標裡有 `pw2 (n + 1)`、`nest f T (n + 1)` 之類可以按定義展開的東西，`show` 可以把目標換成展開後、比較好操作的形式（兩者必須在定義上相等）。
- **`(f' := fun z => q)`**：具名引數，直接指定一個隱式參數的值，讓 Lean 不必去猜。
- **`rw [show A = B by grind]`**：先臨時證明一個等式再拿去改寫，在本章用得非常頻繁（例如 `mid_eq` 之後把 `mid T.a T.b - T.a` 改寫成 `ofReal rhalf * (T.b - T.a)`）。
- **`by_cases h : P`**：分 `P` 成立與不成立兩種情況，各自得到假設 `h : P` 或 `h : ¬P`。
- **`rcases le_total x y with h | h`**：`le_total` 給出 `x ≤ y ∨ y ≤ x`，`rcases … with h | h` 把「或」拆成兩個情況。

## 小結

本章把 Goursat 定理需要的「組合部分」全部處理完：線性函數沿三角形積分為 0（`tri_linear`）、四分後周長減半（`perim_sub1`～`perim_sub4`）、子三角形的挑選（`pick_spec`）與套疊序列的兩個關鍵不等式（`nest_spec`、`nest_jump`）。剩下的「分析部分」——套疊三角形收斂到一點、在該點用複可微性估計積分——由第 171 章（`Goursat`）完成，它是唯一直接 `import Minilib.GoursatPrep` 的模組。
