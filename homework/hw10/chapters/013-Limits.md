# 第 13 章　Limits：ε-δ 極限、導數與連續

> 原始檔：`Minilib/Limits.lean`（約 567 行）　依賴：`Grind`（第 5 章）　新增公理：無

## 本章重點

這一章把微積分最核心的三個概念——**極限**、**導數**、**連續**——用大一微積分課本上的 ε-δ 定義寫進 Lean，並證明它們的基本運算規則：極限的加減乘除、夾擠定理、極限唯一性；導數的和、積、商、鏈式法則、反函數求導；以及 Fermat 引理（內部極值點的導數為零）。

招牌定理有三個：`lim_add`（極限的加法，示範整本書反覆出現的「ε/2 加 `min`」套路）、`deriv_comp`（鏈式法則，用一個巧妙的輔助函數繞開「除以零」的陷阱）、`fermat`（Fermat 引理，後面均值定理的關鍵一步）。

本章**完全不用完備性**（也就是「有上界的集合一定有最小上界」這條實數特有的性質），所以這裡所有定理對任何「線性有序域」都成立，例如有理數也可以。真正需要完備性的介值定理、極值定理、均值定理放在下一章第 14 章（`RealAnalysis`）。後面所有分析相關的章節（數列、級數、積分、指數函數、拓樸……）都建立在本章的定義之上，所以**本章的 ε-δ 證明套路請務必看懂**。

## 數學背景

### 極限的 ε-δ 定義

高中時我們說「當 `x` 很靠近 `a` 時，`f(x)` 很靠近 `L`」，就寫成 `lim_{x→a} f(x) = L`。但「很靠近」不夠精確。ε-δ 定義把它說成一場「挑戰—回應」遊戲：

> 對任何你給我的誤差 `ε > 0`（希望 `f(x)` 跟 `L` 差不到 `ε`），我都能找到一個距離 `δ > 0`，使得只要 `x ≠ a` 且 `x` 跟 `a` 的距離小於 `δ`，就保證 `|f(x) − L| < ε`。

符號寫成：

```
∀ ε > 0, ∃ δ > 0, ∀ x, x ≠ a → |x − a| < δ → |f(x) − L| < ε
```

幾個要注意的地方：

- **`x ≠ a`**：極限只關心 `a` 附近，**不管** `f(a)` 本身是多少（甚至 `f` 在 `a` 沒定義也沒關係）。這點在導數的定義裡很重要，因為差商 `(f(x) − f(a))/(x − a)` 在 `x = a` 時是 `0/0`。
- **`δ` 可以依賴 `ε`**：`ε` 越小，通常 `δ` 也要取越小。
- 在 Lean 裡，「找到 `δ`」就是要**具體給出**一個 `δ`，再證明它可行。

### 證明極限的標準套路

證明「`f + g → L + M`」的紙筆證明是這樣：

1. 給定 `ε > 0`。
2. 因為 `f → L`，對 `ε/2` 有 `δ₁`：`|x − a| < δ₁ ⇒ |f(x) − L| < ε/2`。
3. 因為 `g → M`，對 `ε/2` 有 `δ₂`：`|x − a| < δ₂ ⇒ |g(x) − M| < ε/2`。
4. 取 `δ = min(δ₁, δ₂)`，那麼 `|x − a| < δ` 時兩個條件同時成立。
5. 三角不等式：`|(f + g) − (L + M)| ≤ |f − L| + |g − M| < ε/2 + ε/2 = ε`。

這個「**把 ε 分成兩半，各自要一個 δ，再取 min**」的模式，在本章和後面數列、級數各章會出現幾十次。Lean 版本幾乎是逐行翻譯（見下面 `lim_add` 的精講）。

乘法 `f·g → L·M` 比較麻煩，關鍵是恆等式

```
f·g − L·M = (f − L)·g + L·(g − M)
```

再加上「`g` 在 `a` 附近有界」（因為 `g → M`，取 `ε = 1` 就得 `|g| ≤ |M| + 1`）。

### 導數與連續

- **導數**：`f'(a)` 是差商 `(f(x) − f(a))/(x − a)` 在 `x → a` 時的極限。本章直接把「`f` 在 `a` 的導數是 `f'`」**定義成**這個極限成立。
- **連續**：`f` 在 `a` 連續，就是 `lim_{x→a} f(x) = f(a)`。
- **可微 ⇒ 連續**：因為 `f(x) = f(a) + [差商]·(x − a)`，右邊在 `x → a` 時趨近 `f(a) + f'·0 = f(a)`。

### Fermat 引理

如果 `f` 在內點 `c` 取到局部最大值，而且在 `c` 可微，那 `f'(c) = 0`。直覺：如果 `f'(c) > 0`，往右走一點點 `f` 會變大，跟「`c` 是最大值」矛盾；`f'(c) < 0` 則往左走。

### 「帶距離的空間」：為什麼極限不只定義在實數上

從 v0.38 起，本庫把極限推廣到「任意帶距離的空間 `X` 上取值在有序域 `F` 的函數 `X → F`」，例如之後可以談平面上函數 `ℝ² → ℝ` 的極限。有趣的是，這裡的「距離」**完全不要求**任何性質（連三角不等式都不要），因為極限的代數運算只用到「`dist x a < δ`」這個形狀。唯一需要額外條件的是極限唯一性，要求 `a` 不是**孤立點**（isolated point，也就是 `a` 附近沒有別的點；若 `a` 是孤立點，「`x ≠ a` 且 `dist x a < δ`」的 `x` 根本不存在，任何 `L` 都會滿足定義）。

導數則仍只定義在一維 `F → F`，因為差商需要「除以 `x − a`」。

## 定義與符號

### `DistSpace`：帶距離的空間

```lean
class DistSpace (X : Type) (F : outParam Type) [LinearOrderedField F] where
  dist : X → X → F
```

- 這是一個**型別類別**（type class，可以想成「某型別具備某種結構」的介面，類似 Python 的抽象類別），只有一個欄位 `dist`：兩個點的距離，值在有序域 `F` 裡。
- `[LinearOrderedField F]`：`F` 必須是**線性有序域**（第 4 章 `Order` 定義的：可以加減乘除，而且任兩個元素都能比大小，例如 ℚ、ℝ）。
- `outParam`：告訴 Lean「知道 `X` 就能推出 `F`」，所以使用時不用手寫 `F`。
- 註解特別強調：**不帶任何公理**（不要求對稱、三角不等式），所以實例不會偷偷把額外假設帶進定理。

```lean
noncomputable instance instDistSpaceSelf : DistSpace F F where
  dist x y := abs (x - y)

theorem dist_eq_abs (x y : F) : dist x y = abs (x - y) := rfl
```

有序域 `F` 本身是距離空間，距離是 `|x − y|`。`noncomputable` 是因為 `abs` 的定義用到「`0 ≤ x` 是否成立」的判斷，而這在一般的 `F` 上不能真的用程式算出來（見第 1 章）。`dist_eq_abs` 用 `rfl`（「兩邊依定義就相等」）證明，所以在 `F` 上 `dist x a < δ` 跟 `abs (x - a) < δ` 可以互換。

### `TendsTo`：極限

```lean
/-- ε-δ 極限：`f x → L` 當 `x → a`。 -/
def TendsTo (f : X → F) (a : X) (L : F) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ≠ a → dist x a < δ → abs (f x - L) < ε
```

和上面數學定義一字不差：

| Lean | 數學 |
|---|---|
| `∀ ε, 0 < ε →` | 對每個 `ε > 0` |
| `∃ δ, 0 < δ ∧` | 存在 `δ > 0`，使得 |
| `∀ x, x ≠ a →` | 對每個不等於 `a` 的 `x` |
| `dist x a < δ →` | 若 `x` 與 `a` 距離小於 `δ` |
| `abs (f x - L) < ε` | 則 `|f(x) − L| < ε` |

這是一個 `Prop`（命題）：「`f` 在 `a` 的極限是 `L`」這件事本身是個敘述，可能真也可能假。

**使用一個 `TendsTo` 假設**：`hf : TendsTo f a L` 其實是一個函數，餵給它 `ε` 與 `0 < ε` 的證明，就吐出 `δ` 與性質，寫成 `obtain ⟨δ, hδ, h⟩ := hf ε hε`。

**證明一個 `TendsTo` 目標**：先 `intro ε hε`，再用 `refine ⟨δ, 證明δ>0, fun x hx hd => ?_⟩` 給出 `δ`。

### `NotIsolated`：非孤立點

```lean
def NotIsolated (F : Type) [LinearOrderedField F] {X : Type} [DistSpace X F] (a : X) : Prop :=
  ∀ δ : F, 0 < δ → ∃ x, x ≠ a ∧ dist x a < δ
```

「不管 `δ` 多小，`a` 的 `δ` 範圍內都有別的點」。在 `F` 自己身上，取 `a + δ/2` 就好（定理 `notIsolated_self`）。

### `HasDerivAt`：導數

```lean
/-- `f` 在 `a` 的導數為 `f'`（差商的 ε-δ 極限）。 -/
def HasDerivAt (f : F → F) (a f' : F) : Prop :=
  TendsTo (fun x => (f x - f a) / (x - a)) a f'
```

「`f` 在 `a` 的導數是 `f'`」＝「差商函數 `x ↦ (f x − f a)/(x − a)` 在 `a` 的極限是 `f'`」。注意這是一個**關係**而不是一個「求導數的函數」：本庫不寫 `deriv f a = …`，而是寫 `HasDerivAt f a f'`。這樣就不用處理「不可微時導數是什麼」的問題。

### `ContinuousAt`、`ContinuousOn`：連續

```lean
def ContinuousAt (f : X → F) (a : X) : Prop :=
  TendsTo f a (f a)

def ContinuousOn (f : F → F) (a b : F) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ContinuousAt f x
```

`ContinuousAt` 就是「極限值等於函數值」。`ContinuousOn f a b` 表示 `f` 在閉區間 `[a, b]` 的每一點都連續（注意：在端點 `a` 也要求「雙邊」連續，比課本的「單邊連續」稍強，但對本庫的用途足夠）。

### 會用到的輔助定義（來自第 4 章 `Order`）

- `half ε`：定義成 `ε * inv (1 + 1)`，也就是 `ε/2`。常用引理 `half_pos`（`ε > 0 ⇒ ε/2 > 0`）、`half_add`（`ε/2 + ε/2 = ε`）、`half_lt_self`。
- `min a b`、`lt_min`（兩個都大於 0 則 min 也大於 0）、`min_le_left`、`min_le_right`。
- `abs x`：定義為 `if 0 ≤ x then x else -x`。
- 本庫的 `<` 定義為 `≤ ∧ ≠`（見第 4 章），所以 `hA : 0 < abs L` 的 `hA.right` 就是 `0 ≠ abs L`。這在本章常被拿來產生「不等於零」的證明。

## 招牌定理精講

### 定理：`LinearOrderedField.lim_add`

- **Lean 敘述**：

```lean
theorem lim_add {f g : X → F} {a : X} {L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x + g x) a (L + M) := by
```

- **白話翻譯**：
  - `f g : X → F`：兩個函數（大括號表示 Lean 會自己推斷，呼叫時不用寫）。
  - `a : X`：要取極限的點；`L M : F`：兩個極限值。
  - `hf`：`x → a` 時 `f(x) → L`；`hg`：`g(x) → M`。
  - 結論：`x → a` 時 `f(x) + g(x) → L + M`。也就是「**和的極限等於極限的和**」。

- **證明思路**：就是「數學背景」裡的五步：給 `ε`；對 `ε/2` 分別拿 `δ₁`、`δ₂`；取 `δ = min(δ₁, δ₂)`；兩個估計都成立；三角不等式加起來。

- **Lean 證明逐段解說**：

```lean
  intro ε hε
```
目標是 `TendsTo …`，依定義是 `∀ ε, 0 < ε → …`，`intro` 把 `ε` 和 `hε : 0 < ε` 拿進來。（對應「給定 `ε > 0`」）

```lean
  obtain ⟨δ1, hδ1, h1⟩ := hf (half ε) (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg (half ε) (half_pos hε)
```
把 `ε/2`（`half ε`）和它是正數的證明（`half_pos hε`）餵給 `hf`，得到一個「存在 `δ`」的敘述；`obtain ⟨δ1, hδ1, h1⟩` 把它拆成三塊：`δ1`、`hδ1 : 0 < δ1`、`h1 : ∀ x, x ≠ a → dist x a < δ1 → abs (f x - L) < half ε`。對 `g` 同理。（對應步驟 2、3）

```lean
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hd => ?_⟩
```
`refine` 是「先給出答案的骨架，留下 `?_` 洞讓之後填」的策略指令。這裡宣告 `δ := min δ1 δ2`，用 `lt_min` 證明它大於 0，剩下的部分（對每個 `x`…）用 `fun x hx hd => ?_` 把 `x`、`hx : x ≠ a`、`hd : dist x a < min δ1 δ2` 引入，留一個洞。（對應步驟 4）

```lean
  have := h1 x hx (lt_of_lt_of_le hd (min_le_left _ _))
  have := h2 x hx (lt_of_lt_of_le hd (min_le_right _ _))
  have := half_add ε
```
- `lt_of_lt_of_le hd (min_le_left _ _)`：由 `dist x a < min δ1 δ2` 與 `min δ1 δ2 ≤ δ1` 得到 `dist x a < δ1`，於是 `h1` 給出 `|f x − L| < ε/2`。
- 同樣得到 `|g x − M| < ε/2`。
- 再記下 `ε/2 + ε/2 = ε`。
- `have := …` 不取名字，事實會以匿名假設 `this` 放進環境，之後的 `grind` 會自動看到它們。

```lean
  show abs (f x + g x - (L + M)) < ε
  grind [abs]
```
`show` 把目標「展開」成我們看得懂的形式（原本目標是 `abs ((fun x => f x + g x) x - (L + M)) < ε`，`show` 確認它依定義等於這個樣子）。最後 `grind [abs]`：把 `abs` 的定義（`if 0 ≤ x then x else -x`）展開，`grind` 會對每個 `if` 分情況，再用線性不等式推理完成——這就是「三角不等式＋加起來」的自動化版本。（對應步驟 5）

> **套路總結**：本章幾乎每個極限定理都長這樣：`intro ε hε` → 對假設 `obtain` 出各自的 `δ` → `refine ⟨min …, lt_min …, fun x hx hd => ?_⟩` → 用 `lt_of_lt_of_le hd (min_le_left/right _ _)` 把 `dist x a < min …` 降成各自的條件 → 收集不等式 → `grind [abs]` 收尾。讀懂這一個，`lim_neg`、`tendsTo_squeeze`、`tendsTo_congr_near`、`lim_lt_lim_false_of` 都能讀懂。

`lim_mul` 是同一套路的加強版：它要了**三個** `δ`（`δ0` 用來保證 `|g x| ≤ |M| + 1`，`δ1`、`δ2` 分別讓 `|f x − L| < (ε/2)/(|M|+1)`、`|g x − M| < (ε/2)/(|L|+1)`），取 `min δ0 (min δ1 δ2)`，再用恆等式 `(f x - L) * g x + L * (g x - M) = f x * g x - L * M` 與三角不等式 `abs_triangle` 估計。因為 `grind` 不處理除法（見第 5 章），程式碼先手動用 `div_mul_cancel` 寫下 `(ε/2)/(|M|+1) · (|M|+1) = ε/2` 等事實，再讓 `grind` 做剩下的線性推理。

### 定理：`LinearOrderedField.deriv_comp`（鏈式法則）

- **Lean 敘述**：

```lean
theorem deriv_comp {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g (f a) g') :
    HasDerivAt (fun x => g (f x)) a (g' * f') := by
```

- **白話翻譯**：
  - `hf`：`f` 在 `a` 的導數是 `f'`。
  - `hg`：`g` 在 `f(a)` 的導數是 `g'`。
  - 結論：合成函數 `x ↦ g(f(x))` 在 `a` 的導數是 `g' · f'`，也就是 `(g ∘ f)'(a) = g'(f(a)) · f'(a)`。

- **證明思路**：
  直覺上的寫法是
  ```
  (g(f x) − g(f a))/(x − a) = [(g(f x) − g(f a))/(f x − f a)] · [(f x − f a)/(x − a)]
  ```
  左括號 → `g'`，右括號 → `f'`。但這有個漏洞：`f x` 可能剛好等於 `f a`（例如 `f` 是常數），這時左括號是 `0/0`！

  標準的修補辦法是定義一個輔助函數
  ```
  H(y) = g'                              若 y = f(a)
       = (g(y) − g(f a))/(y − f a)        若 y ≠ f(a)
  ```
  那麼：
  1. `H` 在 `f(a)` 連續（`y ≠ f a` 時就是 `g` 的差商，極限是 `g'`；而 `H(f a)` 剛好定義成 `g'`）。
  2. `f` 可微所以在 `a` 連續，於是 `H(f(x)) → H(f(a)) = g'`（合成）。
  3. **對每個 `x ≠ a` 都成立**：`H(f x) · (f x − f a)/(x − a) = (g(f x) − g(f a))/(x − a)`。
     - 若 `f x = f a`：兩邊都是 0。
     - 若 `f x ≠ f a`：分子分母相消。
  4. 左邊的極限是 `g' · f'`（極限乘法），所以右邊（就是 `g ∘ f` 的差商）也是。

- **Lean 證明逐段解說**：

```lean
  let H : F → F := fun y =>
    if y = f a then g' else (g y - g (f a)) / (y - f a)
```
用 `let` 在證明中定義區域函數 `H`。`if y = f a then … else …` 需要「`y = f a` 可判定」，這由檔案開頭的 `attribute [local instance] Classical.propDecidable` 提供（任何命題都視為可判定，見「本章值得注意的 Lean 寫法」）。

```lean
  have hHval : H (f a) = g' := by
    dsimp [H]
    rw [ite_eq_left (Eq.refl (f a))]
  have hH : TendsTo H (f a) g' := by
    apply tendsTo_congr (f := fun y => (g y - g (f a)) / (y - f a)) ?_ hg
    intro y hy
    dsimp [H]
    rw [ite_eq_right hy]
```
- `hHval`：`dsimp [H]` 把 `H` 展開成 `if`；`ite_eq_left` 說「條件成立時 `if` 等於 then 分支」。（`ite` 是 Lean 中 if-then-else 的內部名稱。）
- `hH`：`H` 在 `f a` 的極限是 `g'`。用 `tendsTo_congr`：「兩個函數在 `a` 以外處處相等，極限就相同」。`hg` 本來就是 `g` 的差商趨近 `g'`；剩下要證 `y ≠ f a` 時 `H y` 等於差商，用 `ite_eq_right hy`（條件不成立時取 else 分支）。（對應步驟 1）

```lean
  have hcomp : TendsTo (fun x => H (f x)) a g' :=
    tendsTo_comp (deriv_continuous hf) hH hHval
```
`deriv_continuous hf`：`f` 在 `a` 連續；`tendsTo_comp` 是本章的極限合成定理，需要「外層函數在 `b` 的值剛好是極限」這個條件 `hHval`。（對應步驟 2）

```lean
  apply tendsTo_congr
    (f := fun x => H (f x) * ((f x - f a) / (x - a))) ?_
    (lim_mul hcomp hf)
```
`lim_mul hcomp hf` 給出 `H(f x) · 差商 → g' · f'`。再用 `tendsTo_congr` 把它轉成 `g ∘ f` 的差商。（對應步驟 4，剩下步驟 3 的恆等式待證）

```lean
  intro x hx
  show H (f x) * ((f x - f a) / (x - a)) =
      (g (f x) - g (f a)) / (x - a)
  cases em (f x = f a) with
  | inl heq =>
    rw [heq]
    dsimp [H]
    rw [ite_eq_left (Eq.refl (f a))]
    have h0 : (f a - f a) / (x - a) = 0 := by
      rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
    have h1 : (g (f a) - g (f a)) / (x - a) = 0 := by
      rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
    rw [h0, h1, Ring.mul_zero]
  | inr hne =>
    dsimp [H]
    rw [ite_eq_right hne]
    exact Field.div_mul_div_cancel (g (f x) - g (f a))
      (f x - f a) (x - a) (fun h => hne (Ring.sub_eq_zero h))
```
`em` 是排中律（excluded middle）：`f x = f a` 或不等於。
- `inl` 分支（相等）：把 `f x` 換成 `f a`，兩邊的分子都是 `0`，用 `sub_self`（`a − a = 0`）、`div_eq_mul_inv`（`a/b = a · b⁻¹`）、`zero_mul` 化成 `0`。
- `inr` 分支（不等）：`H (f x)` 取 else 分支，用 `div_mul_div_cancel`（`(p/q)·(q/r) = p/r`，需要 `q ≠ 0`）收尾；`q ≠ 0` 由 `f x ≠ f a` 透過 `sub_eq_zero`（`x − y = 0 ⇒ x = y`）推出。

（對應步驟 3）

### 定理：`LinearOrderedField.fermat`（Fermat 引理）

- **Lean 敘述**：

```lean
theorem fermat {f : F → F} {c f' : F}
    (hmax : ∃ δ, 0 < δ ∧ ∀ y, abs (y - c) < δ → f y ≤ f c)
    (hf : HasDerivAt f c f') : f' = 0 := by
```

- **白話翻譯**：
  - `hmax`：`c` 是 `f` 的**局部最大值點**——存在 `δ > 0`，使得 `|y − c| < δ` 時 `f(y) ≤ f(c)`。
  - `hf`：`f` 在 `c` 可微，導數是 `f'`。
  - 結論：`f' = 0`。

- **證明思路**（反證法）：假設 `f' ≠ 0`。
  1. 取 `ε = |f'| > 0`，由導數定義得 `δ₁`：`0 < |x − c| < δ₁` 時差商 `q(x)` 滿足 `|q(x) − f'| < |f'|`，這表示 **`q(x)` 跟 `f'` 同號**。
  2. 令 `δ = min(δ₁, δ₂)`（`δ₂` 是局部最大的範圍）。
  3. 若 `f' > 0`，取 `x = c + δ/2`：`q(x) > 0` 且 `x − c > 0`，所以 `f(x) − f(c) = q(x)·(x − c) > 0`，即 `f(x) > f(c)`，與局部最大矛盾。
  4. 若 `f' < 0`，取 `x = c − δ/2`：`q(x) < 0` 且 `x − c < 0`，兩負相乘仍 `> 0`，同樣矛盾。

- **Lean 證明逐段解說**：

```lean
  refine by_contra fun hne => ?_
  obtain ⟨δ2, hδ2, hmax⟩ := hmax
  obtain ⟨δ1, hδ1, h1⟩ := hf (abs f') (abs_pos_of_ne hne)
```
`by_contra`（第 2 章 `Logic`）：要證 `p`，只要從 `¬p` 推出 `False`。這裡 `hne : ¬ (f' = 0)`。然後拆開局部最大的假設，並對 `ε = |f'|`（`abs_pos_of_ne hne` 證明它 `> 0`）使用導數定義。（對應步驟 1）

```lean
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  have := half_pos hδ
  have := half_lt_self hδ
  have := min_le_left δ1 δ2
  have := min_le_right δ1 δ2
```
準備好 `δ/2 > 0`、`δ/2 < δ`、`δ ≤ δ₁`、`δ ≤ δ₂` 等事實，留給之後的 `grind` 使用。（對應步驟 2）

```lean
  have key : ∀ x, abs (x - c) < min δ1 δ2 → 0 < (f x - f c) / (x - c) * (x - c) → False :=
    fun x hx hpos => by
      have hxc : x - c ≠ 0 := fun h => by rw [h, Ring.mul_zero] at hpos; exact lt_irrefl _ hpos
      rw [div_mul_cancel _ _ hxc] at hpos
      have := hmax x (by grind); grind
```
共用的小引理 `key`：「若 `x` 在範圍內，而且 `q(x)·(x − c) > 0`，就矛盾」。先證 `x − c ≠ 0`（否則乘積是 0，不可能 `> 0`），再用 `div_mul_cancel`（`a/b · b = a`）化成 `f x − f c > 0`，和 `hmax x …`（`f x ≤ f c`）用 `grind` 推出矛盾。

```lean
  cases le_total f' 0 with
  | inl hneg =>
    have hq : abs ((f (c - half (min δ1 δ2)) - f c) / (c - half (min δ1 δ2) - c) - f') < abs f' :=
      h1 _ (by grind) (by show abs (c - half (min δ1 δ2) - c) < δ1; grind [abs])
    exact key (c - half (min δ1 δ2)) (by grind [abs]) (mul_pos_of_neg (by grind [abs]) (by grind))
  | inr hpos =>
    have hq : abs ((f (c + half (min δ1 δ2)) - f c) / (c + half (min δ1 δ2) - c) - f') < abs f' :=
      h1 _ (by grind) (by show abs (c + half (min δ1 δ2) - c) < δ1; grind [abs])
    exact key (c + half (min δ1 δ2)) (by grind [abs]) (mul_pos (by grind [abs]) (by grind))
```
`le_total f' 0`：`f' ≤ 0` 或 `0 ≤ f'`（配合 `hne` 其實是嚴格的）。
- `f' ≤ 0`：取 `x = c − δ/2`。`hq` 是差商估計（`h1` 需要 `x ≠ c` 和 `|x − c| < δ₁`，都交給 `grind`）。然後用 `mul_pos_of_neg`（兩個負數相乘為正），第一個因子「差商 `< 0`」由 `hq` 和 `f' ≤ 0` 經 `grind [abs]` 得出，第二個因子 `x − c < 0` 由 `grind` 得出。
- `0 ≤ f'`：對稱地取 `x = c + δ/2`，用 `mul_pos`（兩正相乘為正）。

（對應步驟 3、4）

## 其他定理一覽

### 極限

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `lim_const` | 常數函數 `c` 的極限是 `c` | 任取 `δ = 1`，`|c − c| = 0 < ε` 交給 `grind [abs]` |
| `lim_neg` | `f → L ⇒ −f → −L` | 同一個 `δ`，`|−f + L| = |f − L|` |
| `lim_mul` | `f → L, g → M ⇒ fg → LM` | 三個 `δ` 取 min、局部有界、`fg − LM = (f−L)g + L(g−M)` 與三角不等式 |
| `lim_id` | `x → a` 時 `x → a`（在 `F` 上） | 直接取 `δ = ε` |
| `lim_sub` | 差的極限是極限的差 | `lim_add` 加 `lim_neg` 再 `simpa [sub_eq_add_neg]` |
| `lim_sub_id` | `x − a → 0` | `lim_sub (lim_id a) (lim_const a a)` |
| `tendsTo_comp` | `f → b`、`h → L`、`h(b) = L` ⇒ `h ∘ f → L` | 先對 `h` 拿 `δ`，再拿它當 `f` 的 `ε`；`f x = b` 的情形另外用 `hval` 處理 |
| `tendsTo_congr` | 兩函數在 `a` 以外相等，極限相同 | 同一個 `δ`，用 `rwa` 改寫 |
| `tendsTo_congr_near` | 只要在 `a` 的某個 `δ0` 範圍內相等就行 | `δ` 取 `min δ δ0` |
| `tendsTo_eventually_pos` | `f → L > 0` ⇒ `a` 附近 `f > 0` | 取 `ε = L/2` |
| `notIsolated_self` | 有序域中每點都非孤立 | 取 `a + δ/2` |
| `lim_inv` | `g → L ≠ 0 ⇒ 1/g → 1/L` | 先讓 `|g| > |L|/2`，再估 `|1/g − 1/L| = |g − L|/(|g||L|)` |
| `lim_lt_lim_false_of`、`lim_lt_lim_false` | `L < M` 時 `f` 不可能同時趨近 `L` 與 `M` | 取 `ε = (M−L)/2`，由非孤立找到一個點兩邊都要成立，矛盾 |
| `lim_unique_of`、`lim_unique` | **極限唯一**（一般版要 `NotIsolated`；一維版自動成立） | 反證＋`le_total` 分兩種大小關係套上一條 |
| `tendsTo_squeeze` | **夾擠定理**：`f ≤ g ≤ h`、`f, h → L` ⇒ `g → L` | `L − ε < f ≤ g ≤ h < L + ε` |

### 導數

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `deriv_eq_of` | 導數值可以換成相等的式子 | `e ▸ h` |
| `deriv_const` | 常數的導數是 0 | 差商恆為 0，`tendsTo_congr` 到 `lim_const 0` |
| `deriv_id` | `x` 的導數是 1 | 差商恆為 1（`x ≠ a` 時 `(x−a)/(x−a) = 1`） |
| `deriv_add`、`deriv_neg`、`deriv_sub` | 和、負、差的導數 | 差商拆開後套 `lim_add`／`lim_neg` |
| `deriv_continuous` | **可微 ⇒ 連續** | `f x = f a + 差商·(x − a)`，右邊趨近 `f a + f'·0` |
| `deriv_mul` | **乘積法則** `(fg)' = f'g + fg'` | `fg − f(a)g(a) = (f − f(a))g + f(a)(g − g(a))`，用 `g` 的連續性 |
| `deriv_const_mul` | `(cf)' = cf'` | 乘積法則配上 `deriv_const` |
| `deriv_inv` | `(1/f)' = −f'/f²`（`f(a) ≠ 0`） | 差商寫成 `−[差商]·(1/f x)(1/f a)`，在 `f x ≠ 0` 的範圍內用 `tendsTo_congr_near` |
| `deriv_div` | **商法則** `(f/g)' = (f'g − fg')/g²` | `f · (1/g)` 用乘積法則加 `deriv_inv`，再整理 |
| `local_max_of_global` | `[a,b]` 上的全域最大值若落在內點 `c`，就是局部最大值 | 取 `δ = min(c − a, b − c)` |
| `deriv_inverse_local` | **反函數求導**（局部版）：`g'(f a) = 1/f'(a)` | `g` 的差商等於 `f` 的差商在 `g y` 處的倒數，合成再套 `lim_inv` |
| `deriv_inverse` | 反函數求導（全域版） | 取 `r = 1` 套局部版 |

### 連續

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `continuousAt_const`、`continuousAt_id` | 常數、恆等函數連續 | 直接是 `lim_const`、`lim_id` |
| `continuousAt_add`／`neg`／`sub`／`mul`／`const_mul` | 連續函數的和、負、差、積、常數倍仍連續 | 直接套對應的極限定理 |
| `continuousAt_comp` | 連續函數的合成連續 | `tendsTo_comp hf hg rfl` |
| `continuousAt_local_bound` | 連續點附近 `f` 有上界 | 取 `ε = 1`，上界 `|f x| + 1` |
| `continuousAt_gap` | `f x < M` 且連續 ⇒ 附近 `f ≤ C` 且 `C < M` | 取 `ε = (M − f x)/2`，`C = f x + (M − f x)/2` |
| `continuousAt_of_deriv` | 可微 ⇒ 連續（`ContinuousAt` 版） | 就是 `deriv_continuous` |

`continuousAt_local_bound` 與 `continuousAt_gap` 看起來很小，但它們是下一章證明極值定理時「有限覆蓋」論證的零件。

## 本章值得注意的 Lean 寫法

- **`obtain ⟨δ, hδ, h⟩ := hf ε hε`**：把「存在 `δ`，使得 `0 < δ` 且 …」拆成三個名字。尖括號 `⟨…⟩` 同時用在「拆開」與「組合」：`refine ⟨min δ1 δ2, lt_min hδ1 hδ2, …⟩` 就是反過來把三塊組成一個存在證明。

- **`refine … ?_`**：給出部分答案，`?_` 是留給後續策略指令填的洞。和 `exact` 不同，`exact` 要一次給完整答案。

- **`fun x hx hd => ?_`**：因為目標是「`∀ x, x ≠ a → dist x a < δ → …`」，在 Lean 裡它就是一個函數型別，所以可以直接寫 `fun` 來證明。

- **`lt_of_lt_of_le hd (min_le_left _ _)`**：「`a < b` 且 `b ≤ c` ⇒ `a < c`」。這個組合在本章出現幾十次，就是「`dist < min δ1 δ2 ≤ δ1`」。底線 `_` 讓 Lean 自己推斷參數。

- **`have := …`（不取名字）**：把一個事實丟進環境，名字是 `this`（被下一個 `have :=` 遮住後就叫不到了，但 `grind` 仍然看得到全部）。本章常先堆好一堆 `have :=` 再一次 `grind`。

- **`grind [abs]`**：`grind` 是 Lean core 的自動化策略指令，透過第 5 章 `Grind` 的橋接，能在本庫的有序域上做環恆等式與線性不等式推理。方括號裡的 `abs` 表示「把 `abs` 的定義展開」，展開後是 `if 0 ≤ x then x else -x`，`grind` 會自動分情況討論。這讓所有「絕對值不等式」幾乎一行解決。限制：`grind` **不處理除法**，所以遇到 `/` 要先用 `div_mul_cancel` 之類的引理手動化成乘法，再把事實餵給 `grind`（`lim_mul`、`lim_inv` 都是這麼做的）。

- **`show 目標`**：當目標的樣子是 `(fun x => …) x` 這種沒化簡的形式時，用 `show` 寫出「我認為目標是這個」，只要依定義相等 Lean 就接受，之後的 `grind`、`rw` 比較好用。

- **`attribute [local instance] Classical.propDecidable`**：宣告「在這個檔案中，每個命題都可判定（不是真就是假）」。有了它才能寫 `if y = f a then … else …` 和 `by_cases heq : f x = b`。這是古典邏輯（第 2 章），不是新公理——`Classical.propDecidable` 由 Lean 內建的選擇公理推出。

- **`by_cases h : P`** 與 **`cases em P with | inl … | inr …`**：兩種「分成 `P` 成立／不成立兩種情況」的寫法，效果相同。`em` 就是排中律 `P ∨ ¬P`。

- **`cases le_total L M with | inl hle => … | inr hle => …`**：對「`L ≤ M` 或 `M ≤ L`」分情況。

- **`e ▸ h`**（`deriv_eq_of`）：三角形符號表示「用等式 `e : d = d'` 把 `h` 裡的 `d` 換成 `d'`」。

- **`let H : F → F := …` 與 `dsimp [H]`**：證明中的區域定義；`dsimp [H]` 把 `H` 展開成它的定義。`ite_eq_left`／`ite_eq_right` 則分別在條件成立／不成立時把 `if` 化簡成 then／else 分支。

- **`apply tendsTo_congr (f := …) ?_ (lim_mul hcomp hf)`**：用具名參數 `(f := …)` 指定隱式參數 `f`。這是本章「先算一個好算的函數的極限，再說它跟目標函數相等」的標準寫法。

- **`simpa [Ring.sub_eq_add_neg] using h`**（`lim_sub`）：先用規則化簡 `h` 和目標，再用 `h` 收尾。

- **`noncomputable instance`**：實例的內容用到不可計算的 `abs`，所以要標記（見第 1 章）。

- **`class … (F : outParam Type)`**：讓型別類別的某個參數由其他參數「推出來」，不必手寫。

## 小結

本章用最樸素的 ε-δ 定義建立了極限、導數、連續，並證完大一微積分的求導法則（和、積、商、鏈式、反函數）與 Fermat 引理。證明的核心套路是「`obtain` 拿 `δ`、`min` 合併、`grind [abs]` 收尾」，配上 `tendsTo_congr` 把複雜函數換成好算的函數。

直接依賴本章的模組有：第 14 章（`RealAnalysis`，加上完備性證明 IVT/EVT/MVT）、第 17 章（`Sequence`，數列極限）、第 52 章（`Calculus`）、第 56 章（`UniformLimit`）。透過它們，後面所有分析章節（指數、對數、積分、拓樸、複分析……）都建立在本章之上。
