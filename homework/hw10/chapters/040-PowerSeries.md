# 第 40 章　PowerSeries：形式冪級數環

> 原始檔：`Minilib/PowerSeries.lean`（約 337 行）　依賴：`Binomial`（第 6 章）　新增公理：無

## 本章重點

這一章在任意交換環 `R` 上建立**形式冪級數環** `PS R`，並證明它本身也是一個交換環（`PS.commRing`）。所謂形式冪級數，就是把 `a₀ + a₁t + a₂t² + ⋯` 只當成「一串係數」來看，完全不管它收不收斂。乘法定義成**卷積**（convolution，下面會解釋），而結合律、交換律的證明，核心技巧只有兩個：「交換雙重和的順序」與「把兩個指示條件合併成一個」。

本章另外定義了單項式 `mono d a`、常數 `C a`、變數 `T`，證明「乘上單項式等於把係數往後平移」（`mono_mul_apply`），以及次數上界 `DegLe` 在乘法下會相加（`DegLe.mul`）。這些工具最重要的用途是第 50 章（`CayleyHamilton`）：那裡要算特徵多項式 `det(tI − A)`，需要一個「真正的環」當作矩陣的係數環，而 `PS R` 正好滿足需求。

## 數學背景

### 什麼是形式冪級數？

微積分裡的冪級數 `Σ aₖ xᵏ` 要討論收斂半徑；**形式**冪級數（formal power series）則完全不代值進去，只把它當成係數序列 `(a₀, a₁, a₂, …)`。因此在 Lean 裡最直接的表示法就是一個函式 `ℕ → R`：給它 `k`，它回傳 `tᵏ` 的係數。

- 兩個冪級數**相等**，就是每個係數都相等。因為它就是函式，所以相等可以直接用 `funext`（函式外延性：兩函式在每一點都相等，則兩函式相等）。
- **加法**、**取負**都是逐項做。
- **乘法**照「多項式乘開」的規則：`tⁱ · tʲ = t^{i+j}`，所以乘積的第 `k` 個係數是所有 `i + j = k` 的 `fᵢ gⱼ` 加起來：

  `(f·g)ₖ = Σ_{i+j=k} fᵢ gⱼ`

  這個運算叫做**卷積**（convolution）。例：`(1 + t)(1 + t) = 1 + 2t + t²`，第 1 項係數 `= f₀g₁ + f₁g₀ = 1 + 1 = 2`。

### 為什麼不用多項式就好？

第 39 章（`Polynomial`）用「係數串列」表示多項式，例如 `[1, 2, 1]`。但同一個多項式可能有很多種串列寫法（`[1, 2, 1]` 和 `[1, 2, 1, 0]`），要變成「相等就是串列相等」得先做正規化，很麻煩，所以那邊的多項式並不是一個環實例。冪級數 `ℕ → R` 則沒有這個問題：相等就是逐項相等。多項式可以看成「次數有上界」的冪級數，本章用 `DegLe f d` 描述這件事。

### 卷積的「方形」寫法

如果直接寫 `Σ_{i+j=k}`，要對「三角形區域」求和，交換順序時邊界很難處理。本章的技巧是改寫成**方形**雙重和，加上**指示函數**（indicator，條件成立時取值、不成立時取 0）：

`(f·g)ₖ = Σ_{i=0}^{k} Σ_{j=0}^{k} [i + j = k] · fᵢ gⱼ`

這樣兩個求和的範圍互不相干，交換順序就只是 `Σᵢ Σⱼ = Σⱼ Σᵢ`。

### 結合律的紙筆證明

`((fg)h)ₖ` 和 `(f(gh))ₖ` 都可以展開成同一個三重和

`Σ_{i+j+l=k} fᵢ gⱼ hₗ`。

例如左邊：`((fg)h)ₖ = Σ_{m+l=k} (fg)ₘ hₗ = Σ_{m+l=k} Σ_{i+j=m} fᵢ gⱼ hₗ`；把「`m + l = k` 且 `i + j = m`」這兩個條件合併成「`i + j + l = k`」（`m` 被唯一決定），就得到三重和。右邊同理。兩邊相同，結合律成立。

## 定義與符號

### 有限和的補充（`namespace Binomial`）

第 6 章定義了 `sumRange f n = f 0 + ⋯ + f (n−1)`。本章先補幾個工具：

| 名稱 | 意思 |
|---|---|
| `sumRange_zero'` | 全部加 0，總和為 0 |
| `sumRange_mul` | `(Σ f k) · c = Σ (f k · c)`（右乘分配） |
| `sumRange_comm` | **交換求和順序** `Σᵢ Σⱼ F i j = Σⱼ Σᵢ F i j` |
| `sumRange_ite_eq` | `Σ_{j<n} [j = a] g j = [a < n] g a`：指示和只留下一項 |
| `sumRange_extend` | 若第 `n` 項以後都是 0，求和範圍從 `n` 延長到 `n + d` 不改變值 |

### 冪級數本體

```lean
/-- **形式冪級數**（係數序列）：`f = Σ fₖ tᵏ`。多項式是只有有限項非零的特例。 -/
def PS (R : Type) := Nat → R
```

`PS R` 就是 `Nat → R` 換個名字。接著宣告四個運算的實例（instance，告訴 Lean「`0`、`1`、`+`、`-` 在這個型別上是什麼意思」）：

```lean
instance : Zero (PS R) := ⟨fun _ => 0⟩
instance : One (PS R) := ⟨fun k => if k = 0 then 1 else 0⟩
instance : Add (PS R) := ⟨fun f g k => f k + g k⟩
instance : Neg (PS R) := ⟨fun f k => -f k⟩
```

- 零級數：每個係數都是 0。
- 單位元 `1`：只有常數項是 1，其餘是 0。
- 加法、取負：逐項做。

乘法用卷積：

```lean
/-- 卷積：`(fg)ₖ = Σ_{i, j ≤ k, i + j = k} fᵢ gⱼ`（用指示函數寫成方形雙重和，方便交換順序）。 -/
def conv (f g : PS R) (k : Nat) : R :=
  sumRange (fun i => sumRange (fun j => if i + j = k then f i * g j else 0) (k + 1)) (k + 1)

instance : Mul (PS R) := ⟨conv⟩
```

`i`、`j` 各跑 `0..k`，只有 `i + j = k` 的那些項會被算進去，正是「方形雙重和加指示函數」。

緊接著有一串 `zero_apply`、`one_apply`、`add_apply`、`neg_apply`、`mul_apply`，全部用 `rfl`（定義上就成立）證明，作用只是讓後面可以用 `rw` 把 `(f + g) k` 之類的式子展開。

### 單項式、常數、變數

```lean
/-- 單項式 `a·tᵈ`。 -/
def mono (d : Nat) (a : R) : PS R := fun k => if k = d then a else 0

/-- 常數 `a`。 -/
def C (a : R) : PS R := mono 0 a

/-- 變數 `t`。 -/
def T : PS R := mono 1 1
```

- `mono d a`：只有第 `d` 個係數是 `a`，其餘 0，也就是 `a·tᵈ`。
- `C a`：常數 `a`，即 `a·t⁰`。
- `T`：變數 `t` 本身，即 `1·t¹`。

### 次數上界

```lean
/-- 次數 `≤ d`：`d` 次以上的係數都是 0。 -/
def DegLe (f : PS R) (d : Nat) : Prop := ∀ k, d < k → f k = 0
```

`DegLe f d` 是一個命題（`Prop`）：「所有大於 `d` 的 `k`，係數 `f k` 都是 0」。有某個 `d` 使 `DegLe f d` 成立的冪級數，就是多項式。注意這裡只說「次數至多 `d`」，不是「次數恰好 `d`」，所以不用處理「零多項式的次數」這種麻煩。

## 招牌定理精講

### 定理：`PS.mul_assoc'`

- **Lean 敘述**：

```lean
theorem mul_assoc' (f g h : PS R) : f * g * h = f * (g * h) := by
```

- **白話翻譯**：對任意三個係數在交換環 `R` 裡的冪級數 `f`、`g`、`h`，`(f·g)·h = f·(g·h)`。也就是卷積滿足結合律。
- **證明思路**：照「數學背景」裡的說明，把兩邊的第 `k` 個係數都展開成三重和 `Σ_{i+j+l=k} fᵢ gⱼ hₗ`，然後確認兩個三重和只差求和順序。工作量全落在兩個輔助定理 `conv_conv_left`、`conv_conv_right` 上。
- **Lean 證明逐段解說**：

主定理本身很短：

```lean
theorem mul_assoc' (f g h : PS R) : f * g * h = f * (g * h) := by
  apply ext; intro k
  show conv (f * g) h k = conv f (g * h) k
  rw [conv_conv_left, conv_conv_right, sumRange_comm]
  apply sumRange_congr; intro i _
  rw [sumRange_comm]
```

1. `apply ext; intro k`：要證兩個冪級數相等，改證「每個係數都相等」。`ext` 是本章自己的定理（`funext` 的包裝）。
2. `show conv (f * g) h k = conv f (g * h) k`：`show` 把目標改寫成「定義上相等」的形式，這裡就是把乘法展開成 `conv`。
3. `rw [conv_conv_left, conv_conv_right, ...]`：兩邊都換成三重和。左邊的求和順序是 `l, i, j`，右邊是 `i, j, l`。
4. 接著用兩次 `sumRange_comm`（交換相鄰兩層求和）把 `l` 從最外層換到最內層，兩邊就一模一樣了。`sumRange_congr` 的意思是「逐項相等則和相等」，用來進到內層去做改寫。

真正的工作在 `conv_conv_left`：

```lean
/-- `((fg)h)ₖ = Σ_{i+j+l=k} fᵢ gⱼ hₗ`。 -/
theorem conv_conv_left (f g h : PS R) (k : Nat) :
    conv (f * g) h k = sumRange (fun l => sumRange (fun i => sumRange (fun j =>
      if i + j + l = k then f i * g j * h l else 0) (k + 1)) (k + 1)) (k + 1) := by
  unfold conv
  conv => lhs; rw [sumRange_comm]
  apply sumRange_congr; intro l _
```

- `unfold conv` 把外層的 `conv` 展開成 `Σₘ Σₗ [m + l = k] (fg)ₘ hₗ`。
- `conv => lhs; rw [sumRange_comm]`：注意這裡的 `conv =>` 是 Lean 的**轉換模式**（conversion mode，只對目標的某一部分做改寫）——跟本章定義的函式 `conv` 撞名，但完全無關。`lhs` 表示只處理等號左邊，在那裡交換求和順序，讓 `l` 變成最外層。
- 然後逐個 `l` 證明內層相等。

```lean
  have e1 : ∀ m, m < k + 1 → (if m + l = k then (f * g) m * h l else 0)
      = sumRange (fun i => sumRange (fun j =>
          if m + l = k then (if i + j = m then f i * g j * h l else 0) else 0) (k + 1)) (k + 1) :=
    fun m hm => by
      by_cases hc : m + l = k
      · rw [ite_eq_left hc, mul_apply, conv_eq f g (show m ≤ k by omega), sumRange_mul]
        -- …（省略：逐項把 h l 乘進去）
      · rw [ite_eq_right hc]
        simp only [ite_eq_right hc]; exact (sumRange_sumRange_zero _ _).symm
```

`e1` 把 `(fg)ₘ` 也展開成雙重和。這裡有個細節：`(fg)ₘ` 依定義只對 `i, j ≤ m` 求和，但我們想要的範圍是 `≤ k`。`conv_eq` 這個引理說「求和範圍可以放大到任何 `K ≥ k`」（多出來的項指示條件都不成立，是 0），於是範圍可以統一成 `k + 1`。`by_cases hc` 分「`m + l = k` 成立」與「不成立」兩種情況；不成立時兩邊都是 0。

```lean
  rw [sumRange_congr e1, sumRange_comm]
  apply sumRange_congr; intro i _
  rw [sumRange_comm]
  apply sumRange_congr; intro j _
  exact sumRange_collapse _ i j l k (k + 1) (by omega)
```

最後把 `m` 這層求和換到最內層，然後用 `sumRange_collapse`：

```lean
theorem sumRange_collapse (X : R) (i j l k N : Nat) (hN : k < N) :
    sumRange (fun m => if m + l = k then (if i + j = m then X else 0) else 0) N
      = if i + j + l = k then X else 0 := by
```

它就是紙筆證明中「兩個條件 `m + l = k`、`i + j = m` 合併成 `i + j + l = k`」那一步：對 `m` 求和時，只有 `m = i + j` 那一項可能非 0，所以總和等於 `[i + j + l = k] X`。證明先把被加項改寫成 `if m = i + j then … else 0` 的形式，再套用 `sumRange_ite_eq`。

`conv_conv_right` 結構完全相同，只是展開的是 `(gh)ₘ`，並且最後要多處理一次 `j + l + i = k` 與 `i + j + l = k` 是同一件事（用 `omega` 解決）。

### 定理：`PS.mono_mul_apply`

- **Lean 敘述**：

```lean
theorem mono_mul_apply (d : Nat) (a : R) (f : PS R) (k : Nat) :
    (mono d a * f) k = if d ≤ k then a * f (k - d) else 0 := by
```

- **白話翻譯**：`d` 是單項式的次數、`a` 是它的係數、`f` 是任一冪級數、`k` 是要看的係數位置。定理說：`(a·tᵈ · f)` 的第 `k` 個係數，在 `k ≥ d` 時等於 `a · f_{k−d}`，否則是 0。換句話說，**乘以 `a·tᵈ` 就是把整串係數往後平移 `d` 格再乘 `a`**。
- **證明思路**：卷積 `Σᵢ Σⱼ [i + j = k] (mono d a)ᵢ fⱼ` 裡，`(mono d a)ᵢ` 只有在 `i = d` 時非 0，所以外層求和只剩 `i = d` 那一項；內層 `Σⱼ [d + j = k] a fⱼ` 又只剩 `j = k − d` 那一項（前提是 `k − d` 在範圍內，也就是 `d ≤ k`）。
- **Lean 證明逐段解說**：

```lean
  show conv (mono d a) f k = _
  unfold conv
  rw [sumRange_congr (g := fun i => if i = d then (if d ≤ k then a * f (k - d) else 0) else 0)
    (fun i _ => by
      by_cases hi : i = d
      · subst hi; rw [ite_eq_left rfl]
        -- …（省略：i = d 時，內層和用 sumRange_ite_eq 收成單一項）
      · rw [ite_eq_right hi]
        -- …（省略：i ≠ d 時，(mono d a) i = 0，整個內層和為 0）
        )]
  rw [sumRange_ite_eq]
  by_cases h : d ≤ k
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right h]; split <;> rfl
```

1. `sumRange_congr (g := …)` 先把外層的每一項（也就是對 `j` 的內層和）改寫成「`i = d` 時是答案、否則是 0」的指示形式。`(g := …)` 是**具名參數**語法，直接指定引理中叫 `g` 的那個參數。
2. 括號裡對 `i` 分情況：`i = d` 時用 `subst hi` 把 `i` 代換成 `d`，再分 `d ≤ k` 與否；`i ≠ d` 時，單項式的係數是 0，`split <;> grind` 把兩個分支都證成 0。
3. 外層變成指示和之後，`sumRange_ite_eq` 把它收成 `if d < k + 1 then … else 0`，最後用 `by_cases` 與 `omega` 對齊兩邊的條件。

這個定理立刻推出兩個常用推論：

- `C_mul_apply`：`(C a * f) k = a * f k`（`d = 0`，不平移）。
- `T_mul_apply`：`(T * f) k = if k = 0 then 0 else f (k - 1)`（乘 `t` 就是往後平移一格）。

### 定理：`PS.DegLe.mul`

- **Lean 敘述**：

```lean
theorem DegLe.mul {f g : PS R} {a b : Nat} (hf : DegLe f a) (hg : DegLe g b) : DegLe (f * g) (a + b) :=
```

- **白話翻譯**：`hf` 說 `f` 的次數至多 `a`，`hg` 說 `g` 的次數至多 `b`。定理說 `f·g` 的次數至多 `a + b`。這就是高中學過的「多項式相乘，次數相加」（的不等式版本）。
- **證明思路**：取 `k > a + b`，要證 `(fg)ₖ = 0`。卷積裡每一項 `[i + j = k] fᵢ gⱼ`：若 `i + j ≠ k`，指示函數給 0；若 `i + j = k`，則 `i > a` 或 `j > b` 至少一個成立（否則 `i + j ≤ a + b < k`），對應的 `fᵢ` 或 `gⱼ` 就是 0。所以每一項都是 0，總和是 0。
- **Lean 證明逐段解說**：

```lean
  fun k hk => by
    show conv f g k = 0
    unfold conv
    exact (sumRange_congr fun i _ => (sumRange_congr fun j _ => by
      by_cases h : i + j = k
      · rw [ite_eq_left h]
        rcases Nat.lt_or_ge a i with hi | hi
        · rw [hf i hi]; grind
        · rw [hg j (by omega)]; grind
      · rw [ite_eq_right h]).trans (sumRange_zero' _)).trans (sumRange_zero' _)
```

- `fun k hk => by …`：`DegLe` 的定義是 `∀ k, d < k → …`，所以證明就是一個接收 `k` 和 `hk : a + b < k` 的函式。
- 最外面是兩層 `sumRange_congr … |>.trans (sumRange_zero' _)` 的結構：先把每一項改寫成 0，再用 `sumRange_zero'`（全是 0 的和為 0）。`.trans` 是等式的遞移律：`x = y` 和 `y = z` 接起來得到 `x = z`。
- 中間的 `by_cases h : i + j = k` 分兩種情況；成立時再用 `rcases Nat.lt_or_ge a i with hi | hi` 分「`a < i`」與「`a ≥ i`」：前者 `f i = 0`；後者因為 `i + j = k > a + b` 且 `i ≤ a`，推得 `b < j`（交給 `omega`），所以 `g j = 0`。最後 `grind` 處理 `0 * g j = 0` 或 `f i * 0 = 0` 這類環運算。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `sumRange_zero'`、`sumRange_mul` | 全 0 的和是 0；右乘分配到和裡 | 對 `n` 歸納；用 `mul_sumRange` 加交換律 |
| `sumRange_comm` | 交換兩層有限和的順序 | 對外層長度 `m` 歸納，用 `sumRange_add` 合併 |
| `sumRange_ite_eq` | `Σ_{j<n} [j = a] g j = [a < n] g a` | 對 `n` 歸納，分 `a < n`、`n = a`、其他三種情況 |
| `sumRange_extend` | 後面全是 0 時延長求和範圍不變 | 對延長量 `d` 遞迴 |
| `PS.ext` | 每個係數相等 ⇒ 冪級數相等 | 就是 `funext` |
| `zero_apply`～`mul_apply` | 各運算在第 `k` 項的值 | `rfl` |
| `conv_eq` | 卷積的求和範圍可放大到任何 `K ≥ k` | 內外層各用一次 `sumRange_extend` |
| `sumRange_collapse` | 兩個指示條件合併成 `i + j + l = k` | 改寫成單點指示和後用 `sumRange_ite_eq` |
| `sumRange_sumRange_zero` | 雙重全 0 和為 0 | 兩次 `sumRange_zero'` |
| `conv_conv_left`、`conv_conv_right` | `((fg)h)ₖ`、`(f(gh))ₖ` 都等於三重和 `Σ [i+j+l=k] fᵢgⱼhₗ` | 展開內層卷積、交換順序、`sumRange_collapse` |
| `mul_comm'` | `f * g = g * f` | 交換求和順序後，`i + j = k` 與 `j + i = k` 是同一條件 |
| `one_mul'` | `1 * f = f` | `1` 只有第 0 項非零，外層只剩 `i = 0`，再用 `sumRange_ite_eq` |
| `left_distrib'` | `f(g + h) = fg + fh` | 逐項用 `sumRange_add`，再 `split <;> grind` |
| `PS.commRing` | `PS R` 是交換環 | 加法公理逐項繼承 `R`；乘法公理用上面幾條；`mul_one`、`right_distrib` 由交換律推得 |
| `C_mul_apply`、`T_mul_apply` | 乘常數是逐項乘；乘 `t` 是平移一格 | `mono_mul_apply` 的特例 |
| `C_apply`、`C_add`、`C_neg`、`C_mul`、`C_one`、`C_zero` | `C : R → PS R` 保持加、負、乘、`1`、`0`（是環同態） | 展開後 `split <;> grind`；`C_one` 是 `rfl` |
| `DegLe.mono` | 次數 `≤ d` 且 `d ≤ e` ⇒ 次數 `≤ e` | `omega` |
| `DegLe.add`、`DegLe.neg`、`DegLe.zero` | 次數上界對加、取負封閉；0 的次數 `≤` 任何 `d` | 直接代入係數為 0 |
| `DegLe.C`、`DegLe.T` | 常數次數 `≤ 0`；`t` 次數 `≤ 1` | 展開 `mono` 後 `ite_eq_right` |

## 本章值得注意的 Lean 寫法

- **`def PS (R : Type) := Nat → R`**：用 `def` 給型別取新名字。好處是可以為 `PS R` 單獨宣告 `Mul` 實例（卷積），不會跟「函式的逐點乘法」混在一起。
- **`instance : Mul (PS R) := ⟨conv⟩`**：`⟨…⟩` 是匿名建構子（anonymous constructor），用來填一個只有一個欄位的結構。
- **`instance commRing : CommRing (PS R) where …`**：用 `where` 逐欄位提供型別類別（type class）`CommRing` 需要的證明。欄位名稱（`add_assoc`、`mul_comm`…）對應第 3 章（`Algebra`）中 `Ring`、`CommRing` 的定義。像 `add_assoc _ _ _ := ext fun _ => Ring.add_assoc _ _ _` 意思是「逐項套用 `R` 本身的結合律」。`zero_ne_one h := Ring.zero_ne_one (congrFun h 0)`：若 `0 = 1`（作為冪級數），取第 0 項（`congrFun h 0`）就得到 `R` 裡 `0 = 1`，矛盾。
- **`omit [CommRing R] in`**：本段開頭用 `variable` 宣告了 `[CommRing R]`，但 `ext` 用不到這個假設；`omit … in` 讓下一個定理不帶這個實例參數。
- **`conv => lhs; rw [...]`**：轉換模式，只在目標的指定位置做改寫（這裡是等號左邊）。小心它和本章函式 `conv` 同名但無關。
- **`ite_eq_left h` / `ite_eq_right h`**：Lean core 的定理：已知條件 `c` 成立（或不成立），則 `if c then t else e` 等於 `t`（或 `e`）。本章大量用它來「拆掉 if」。
- **`split <;> grind`**：`split` 對目標裡的 `if` 分成兩個情況，`<;>` 表示「對產生的每個子目標都執行後面的 tactic」。
- **`obtain ⟨d, rfl⟩ : ∃ d, K = k + d := ⟨K - k, by omega⟩`**（`conv_eq` 中）：先證明存在 `d` 使 `K = k + d`，再拆開；`rfl` 樣式會直接把 `K` 全部代換成 `k + d`。
- **`sumRange_congr (g := …) …`**：具名參數，明確告訴 Lean 要把和改寫成哪個函式。
- **`subst hi`**：`hi : i = d` 時，把 `i` 全部換成 `d`（或反向），消掉一個變數。
- **`rcases Nat.lt_or_ge a i with hi | hi`**：把「`a < i` 或 `a ≥ i`」拆成兩個分支，各自得到假設 `hi`。
- **證明項 `(…).trans (…)`**：不進 tactic 模式，直接把等式串接起來。

## 小結

本章把「係數序列」做成交換環 `PS R`，用「方形雙重和 + 指示函數」讓卷積的結合律、交換律化約成交換求和順序。單項式乘法等於平移（`mono_mul_apply`）、次數上界對乘法相加（`DegLe.mul`）是之後處理多項式時最常用的兩個工具。第 50 章（`CayleyHamilton`）以 `PS R` 為係數環，定義特徵矩陣 `tI − A` 與特徵多項式 `det(tI − A)`；第 132 章（`Fubini`）也匯入了本模組。
