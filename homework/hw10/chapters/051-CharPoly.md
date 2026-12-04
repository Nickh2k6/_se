# 第 51 章　CharPoly：特徵多項式的求值與首一性

> 原始檔：`Minilib/CharPoly.lean`（約 186 行）　依賴：`CayleyHamilton`（第 50 章）　新增公理：無

## 本章重點

第 50 章把特徵多項式 `χ_A(t) = det(tI − A)` 定義成形式冪級數環 `PS R` 裡的行列式，但沒有回答兩個很基本的問題：

1. 把一個數 `λ` 代進 `χ_A`，是不是真的等於 `det(λI − A)`？（**求值與行列式交換**，`ev_charPoly`）
2. `χ_A` 的最高次項 `tⁿ` 的係數是不是 1？（**首一性**，monic，`charPoly_monic`）

本章兩個都證了。關鍵工具是「截斷求值」`ev N f x = Σ_{k<N} fₖ xᵏ`：對次數夠低的冪級數，它保持加法與乘法（`ev_add`、`ev_mul`），因此可以一路穿過行列式的遞迴定義（`ev_det`）。全章零公理，結果會在第 201 章（`Eigen`）討論特徵值時用到。

## 數學背景

### 為什麼「代值」需要證明？

在第 50 章，`χ_A` 是一個**形式**冪級數——只是一串係數 `c₀, c₁, c₂, …`，不是函數。要「代值」，就得把係數乘上 `λ` 的次方加起來。但冪級數有無窮多項，一般環上無窮和沒有意義，所以本章定義**截斷求值**：只加前 `N` 項。

```
ev N f x = f₀ + f₁ x + f₂ x² + … + f_{N−1} x^{N−1}
```

若 `f` 其實是次數 `≤ d` 的多項式（`DegLe f d`），而 `N > d`，那 `ev N f x` 就是真正的多項式值。

然後要證明 `ev N (det(tI − A)) λ = det(λI − A)`。直覺上當然對：行列式只是元素的加減乘，而「代值」保持加減乘（這種映射叫**環同態**，ring homomorphism：保持加法、乘法、1 的函數）。但截斷求值**不是**對所有冪級數都保持乘法——例如 `N = 2`、`f = g = t`，`ev 2 (t·t) x = ev 2 (t²) x = 0`（`t²` 被截掉了），而 `ev 2 t x · ev 2 t x = x²`。所以要附帶條件：**兩個因子次數之和 `< N`**（`ev_mul`），乘積才不會被截掉。

### 首一性

`χ_A(t) = det(tI − A)` 的 `tⁿ` 係數為什麼是 1？沿第 0 列展開：

$$\det(tI - A) = (t - a_{00})\det(\text{刪掉第 0 列第 0 行}) + \sum_{j \ge 1} \pm(-a_{0j})\det(M_{0j})$$

- 第一項：刪掉第 0 列第 0 行的子矩陣恰好是 `tI − A'`，其中 `A'` 是 `A` 刪去第 0 列第 0 行；由**歸納假設** `χ_{A'}` 首一、次數 `n−1`，所以 `(t − a₀₀)χ_{A'}` 的 `tⁿ` 係數是 1。
- 其餘項（`j ≥ 1`）：子式 `M₀ⱼ` 刪掉了第 `j` 行，而原本第 `j` 列唯一含 `t` 的元素就在第 `j` 行（對角線上），所以 `M₀ⱼ` 有**一整列不含 `t`**。這樣的行列式次數 `≤ n − 2`（`degLe_det_row`），乘上 `−a₀ⱼ`（常數）後次數仍 `≤ n − 2`，對 `tⁿ` 係數毫無貢獻。

## 定義與符號

本章只有一個新定義：

```lean
/-- 截斷求值 `ev N f x = Σ_{k<N} f_k xᵏ`。 -/
def ev (N : Nat) (f : PS R) (x : R) : R := sumRange (fun k => f k * npow x k) N
```

- `N : Nat`：加到第幾項（不含）。
- `f : PS R`：冪級數，`f k` 是第 `k` 個係數。
- `x : R`：要代入的值。
- `sumRange g N = g 0 + … + g (N−1)`（第 6 章 `Binomial`）；`npow x k` 是 `xᵏ`。

其餘沿用第 50 章的 `charMat`（特徵矩陣 `tI − A`）、`charPoly`（`det(tI − A)`）、`DegLe f d`（`f` 的 `d` 次以上係數都是 0），以及第 40 章的 `PS.C`（常數）、`PS.T`（變數 `t`）。

## 招牌定理精講

### 定理：`PS.ev_mul`

- **Lean 敘述**：

```lean
theorem ev_mul {N a b : Nat} {f g : PS R} (hf : DegLe f a) (hg : DegLe g b) (hN : a + b < N) (x : R) :
    ev N (f * g) x = ev N f x * ev N g x := by
```

- **白話翻譯**：若 `f` 次數 `≤ a`、`g` 次數 `≤ b`，且 `a + b < N`，則截斷求值保持乘法：`(fg)(x) = f(x)·g(x)`。

- **證明思路**：
  1. 左邊：`(fg)ₖ = Σ_{i+j=k} fᵢ gⱼ`（卷積），所以 `Σ_{k<N} (fg)ₖ xᵏ = Σₖ Σᵢ Σⱼ [k = i+j] fᵢ gⱼ x^{i+j}`。
  2. 交換求和順序，把 `k` 放到最裡面；對固定的 `i, j`，`Σₖ [k = i+j](…)` 只剩一項（若 `i + j < N`）或零項。
  3. 右邊 `(Σᵢ fᵢ xⁱ)(Σⱼ gⱼ xʲ) = Σᵢ Σⱼ fᵢ gⱼ xⁱ xʲ`。
  4. 比較每個 `(i, j)`：若 `i + j < N`，兩邊都是 `fᵢ gⱼ x^{i+j}`；若 `i + j ≥ N`，左邊是 0，右邊則因 `i + j ≥ N > a + b`，必有 `i > a`（`fᵢ = 0`）或 `j > b`（`gⱼ = 0`），也是 0。這一步就是「次數夠低」條件派上用場的地方。

- **Lean 證明逐段解說**：

```lean
  unfold ev
  -- 左邊：`Σ_k Σ_i Σ_j [k = i + j] fᵢ gⱼ x^{i+j}`
  have hL : sumRange (fun k => (f * g) k * npow x k) N = sumRange (fun k => sumRange (fun i => sumRange
      (fun j => if k = i + j then f i * g j * npow x (i + j) else 0) N) N) N :=
    sumRange_congr fun k hk => by
      rw [mul_apply, conv_eq f g (show k ≤ N - 1 by omega), show N - 1 + 1 = N by omega, sumRange_mul]
      -- …（省略：逐項比較 if 條件）
```

第 1 步。`mul_apply` 把 `(f * g) k` 展開成第 40 章的卷積 `conv f g k`；原本 `conv` 的求和範圍是 `0..k`，`conv_eq` 允許把範圍放大到任意 `K ≥ k`（多出來的項都是 0），這裡統一放大到 `0..N−1`，方便之後交換求和順序。

```lean
  rw [hL, sumRange_comm, sumRange_mul]
  refine sumRange_congr fun i _ => ?_
  rw [sumRange_comm, mul_sumRange]
  refine sumRange_congr fun j _ => ?_
  rw [sumRange_ite_eq (fun _ => f i * g j * npow x (i + j)) (i + j) N]
```

第 2、3 步。`sumRange_comm` 交換兩層求和（第 40 章）；`sumRange_mul`、`mul_sumRange` 把右邊的乘積展開成雙重和。`refine sumRange_congr fun i _ => ?_` 表示「逐項比較，對每個 `i` 證明」，留下的洞 `?_` 就是新目標。`sumRange_ite_eq` 把 `Σₖ [k = i+j](…)` 收成 `if i + j < N then … else 0`。

```lean
  by_cases h : i + j < N
  · rw [ite_eq_left h, npow_add_R]; grind
  · rw [ite_eq_right h]
    rcases Nat.lt_or_ge a i with hi | hi
    · rw [hf i hi]; grind
    · rw [hg j (by omega)]; grind
```

第 4 步。`i + j < N` 時用 `x^{i+j} = xⁱ xʲ`（`npow_add_R`）；否則左邊為 0，再分 `a < i`（用 `hf` 得 `fᵢ = 0`）或 `i ≤ a`（此時 `j > b`，`omega` 從 `a + b < N ≤ i + j` 推出，用 `hg` 得 `gⱼ = 0`）。

### 定理：`Matrix.ev_det` 與 `Matrix.ev_charPoly`

- **Lean 敘述**：

```lean
theorem ev_det {N : Nat} (x : R) : ∀ (m : Nat) (M : Mat m (PS R)), (∀ i j, DegLe (M i j) 1) → m < N →
    ev N (det m M) x = det m (fun i j => ev N (M i j) x)
```

```lean
theorem ev_charPoly {n : Nat} (A : Mat n R) (x : R) :
    ev (n + 2) (charPoly A) x = det n (fun i j => (if i = j then x else 0) - A i j) := by
```

- **白話翻譯**：
  - `ev_det`：`M` 是元素為冪級數的 `m×m` 矩陣，每個元素次數 `≤ 1`，且 `m < N`。則「先算行列式再代值」等於「每個元素先代值再算行列式」。
  - `ev_charPoly`：`n×n` 矩陣 `A`，把 `x` 代入特徵多項式（加到第 `n+1` 次項就夠了，因為 `χ_A` 次數 `≤ n`），得到 `det(xI − A)`。矩陣 `(if i = j then x else 0) − Aᵢⱼ` 就是 `xI − A`。

- **證明思路**：`ev_det` 對 `m` 歸納，沿第 0 列展開：`det M = Σⱼ (−1)ʲ M₀ⱼ det(M₀ⱼ 的子式)`。代值穿過 `Σ`（`ev_sumFin`）；每一項是三個因子的乘積，次數分別 `≤ 0`、`≤ 1`、`≤ m−1`，總和 `≤ m < N`，可以用 `ev_mul` 拆開；`(−1)ʲ` 代值還是 `(−1)ʲ`（`ev_sign`）；子式由歸納假設處理。`ev_charPoly` 則是把 `ev_det` 套到 `charMat A` 上，再逐元素算出 `ev(t − aᵢᵢ) = x − aᵢᵢ`、`ev(−aᵢⱼ) = −aᵢⱼ`（`ev_charMat`）。

- **Lean 證明逐段解說**：

```lean
  | 0, _, _, hN => ev_C N hN 1 x
```

`0×0` 矩陣行列式是常數 `1`，`ev_C` 說常數代值不變（需 `N > 0`）。

```lean
  | m + 1, M, hM, hN => by
    show ev N (sumFin (m + 1) _) x = sumFin (m + 1) _
    rw [ev_sumFin]
    refine sumFin_congr _ fun j => ?_
    have hD := degLe_det m (minor M j) (fun a b => hM _ _)
```

展開 `det` 的定義成 `sumFin`，用 `ev_sumFin` 把代值移進總和，再逐項比較。`hD`：子式（元素次數 `≤ 1` 的 `m×m` 矩陣）行列式次數 `≤ m`（第 50 章 `degLe_det`）。

```lean
    rw [ev_mul (degLe_sign j.val) ((hM 0 j).mul hD) (by omega), ev_mul (hM 0 j) hD (by omega),
      ev_sign (by omega), ev_det x m (minor M j) (fun a b => hM _ _) (by omega)]
    rfl
```

兩次 `ev_mul`：先拆 `(−1)ʲ · (M₀ⱼ · det(子式))`（次數 `0 + (1 + m) < N`），再拆 `M₀ⱼ · det(子式)`（次數 `1 + m < N`）。接著 `ev_sign` 處理符號，遞迴呼叫 `ev_det` 處理子式。最後兩邊按定義相同，`rfl`。

`ev_charPoly` 的證明只有兩行：

```lean
  rw [charPoly, ev_det x n _ (degLe_charMat A) (by omega)]
  congr 1; funext i j; exact ev_charMat (by omega) A x i j
```

展開 `charPoly`，套 `ev_det`（`degLe_charMat` 提供「元素次數 `≤ 1`」，`n < n + 2` 由 `omega`），再用 `congr 1` 只比較 `det` 的參數矩陣，逐元素用 `ev_charMat`。

### 定理：`Matrix.charPoly_monic`

- **Lean 敘述**：

```lean
theorem charPoly_monic : ∀ (n : Nat) (A : Mat n R), charPoly A n = 1
```

- **白話翻譯**：任何 `n×n` 矩陣的特徵多項式，`tⁿ` 的係數是 1。

- **證明思路**：對 `n` 歸納，就是數學背景裡的論證：`j = 0` 項是 `(t − a₀₀)χ_{A'}`，貢獻 `tⁿ` 係數 `1·1 − a₀₀·0 = 1`；`j ≥ 1` 項次數 `≤ n − 1`，貢獻 0。

- **Lean 證明逐段解說**：

```lean
  | 0, _ => rfl
  | m + 1, A => by
    show det (m + 1) (charMat A) (m + 1) = 1
    unfold det
    rw [PS_sumFin_apply, sumFin_succ]
```

`n = 0`：`det` 是 `1`，第 0 個係數是 1，`rfl`。歸納步驟：展開 `det`，取第 `m+1` 個係數穿進總和（`PS_sumFin_apply`），`sumFin_succ` 把 `j = 0` 那項單獨拆出來：`Σⱼ = (j = 0 項) + Σ_{j'} (j = j'+1 項)`。

```lean
    have hrest : sumFin m (fun j => (npow (-1 : PS R) j.succ.val * (charMat A 0 j.succ
        * det m (minor (charMat A) j.succ))) (m + 1)) = 0 := by
      rw [← sumFin_zero m]
      refine sumFin_congr _ fun j => ?_
      have hrow : ∀ k, DegLe (minor (charMat A) j.succ j k) 0 := fun k => by
        show DegLe ((if j.succ = skip j.succ k then T else 0) + -C (A j.succ (skip j.succ k))) 0
        rw [ite_eq_right (Ne.symm (skip_ne j.succ k))]
        exact (DegLe.zero 0).add (DegLe.C _).neg
      have := degLe_det_row m (minor (charMat A) j.succ) (fun a b => degLe_charMat A _ _) j hrow
      exact ((degLe_sign _).mul ((degLe_charMat A 0 j.succ).mul this)) (m + 1) (by have := j.isLt; omega)
```

`hrest`：其餘項的第 `m+1` 個係數都是 0。
- `hrow`：子式 `minor (charMat A) (j+1)` 的第 `j` 列（原本的第 `j+1` 列）每個元素次數 `≤ 0`——因為取的是第 `skip (j+1) k` 行，而 `skip (j+1) k ≠ j+1`（`skip_ne`），所以 `if` 取 `0`，元素只剩常數 `−A…`。
- `degLe_det_row` 因此給出子式行列式次數 `≤ m − 1`；整項次數 `≤ 0 + 1 + (m − 1) = m < m + 1`，所以第 `m+1` 係數為 0。注意最後一行把 `DegLe` 當函式套用到 `(m + 1)` 與一個 `<` 的證明上。

```lean
    rw [hrest, Ring.add_zero]
    -- `j = 0`：`(t − a₀₀)·χ_{A'}`
    have hm : minor (charMat A) 0 = charMat (minor A 0) := by
      -- …（省略：skip 0 k = k.succ，逐元素比較）
    rw [hm]
```

`hm`：特徵矩陣刪掉第 0 列第 0 行，就是 `A'`（`A` 刪第 0 列第 0 行）的特徵矩陣。所以那一項的子式行列式就是 `χ_{A'}`。

```lean
    show ((npow (-1 : PS R) 0 * ((T + -C (A 0 0)) * charPoly (minor A 0)) : PS R)) (m + 1) = 1
    rw [show npow (-1 : PS R) 0 = 1 from rfl, Ring.one_mul, Ring.right_distrib, PS.add_apply, Ring.neg_mul,
      PS.neg_apply, PS.T_mul_apply, PS.C_mul_apply, ite_eq_right (by omega), Nat.add_sub_cancel,
      charPoly_monic m (minor A 0), degLe_charPoly (minor A 0) (m + 1) (by omega)]
    grind
```

計算 `((t − a₀₀)·χ_{A'})` 的第 `m+1` 係數：分配律拆開，`t·χ_{A'}` 的第 `m+1` 係數是 `χ_{A'}` 的第 `m` 係數（`T_mul_apply`，平移），由**歸納假設** `charPoly_monic m` 為 1；`a₀₀·χ_{A'}` 的第 `m+1` 係數是 `a₀₀ · χ_{A'}` 的第 `m+1` 係數，而 `χ_{A'}` 次數 `≤ m`（`degLe_charPoly`）所以是 0。最後 `1 − a₀₀·0 = 1` 交給 `grind`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `PS.npow_add_R` | `x^{m+n} = xᵐ xⁿ` | 對 `n` 歸納，`grind` |
| `PS.sumRange_neg_R` | `Σ(−uᵢ) = −Σuᵢ` | 對 `N` 歸納 |
| `PS.ev_add`、`PS.ev_neg` | 截斷求值保持加法、取負（**不需**次數條件） | 逐項比較 |
| `PS.ev_C` | 常數 `a` 代值得 `a`（需 `N > 0`） | 只有第 0 項非零，`sumRange_ite_eq` |
| `PS.ev_T` | 變數 `t` 代值得 `x`（需 `N > 1`） | 只有第 1 項非零 |
| `PS.ev_zero` | 零冪級數代值得 0 | 每項為 0 |
| `ev_sumFin` | 代值穿過有限和 `sumFin` | 對項數歸納，`ev_add` |
| `ev_sign` | `(−1)ʲ`（在 `PS R`）代值得 `(−1)ʲ`（在 `R`） | 對 `j` 歸納，`ev_mul` + `ev_neg` + `ev_C` |
| `ev_charMat` | 特徵矩陣元素代值：`(if i = j then x else 0) − Aᵢⱼ` | `ev_add`、`ev_neg`、`ev_C`、`ev_T` |
| `degLe_det_row` | 元素次數 `≤ 1` 且某一列次數 `≤ 0` ⇒ 行列式次數 `≤ m − 1` | 對 `m` 歸納；若那一列是第 0 列直接算，否則用歸納假設於子式 |

## 本章值得注意的 Lean 寫法

- **`refine sumFin_congr _ fun j => ?_`**：`refine` 允許留洞 `?_`；這裡的意思是「用 `sumFin_congr` 化成逐項比較，對每個 `j` 的目標留給下一行處理」。
- **`split` 搭配 `next h => …`**：在 `ev_C` 中，`split` 把 `if` 拆成兩個分支，`next h =>` 替第一個分支的條件取名為 `h`。
- **`cases r using Fin.cases with | zero => … | succ r' => …`**（`degLe_det_row`）：對 `Fin (m+1)` 的元素分「是 0」與「是 `r'+1`」兩種情況。
- **`show … (m + 1) = 1` 中的型別註記 `(… : PS R)`**：明確告訴 Lean 括號裡的表達式是冪級數，之後才能把它當函式套到 `(m + 1)` 上取係數。
- **把 `DegLe` 當函式用**：`DegLe f d` 定義為 `∀ k, d < k → f k = 0`，所以 `(…證明…) (m + 1) (by omega)` 直接得到「第 `m+1` 係數是 0」。
- **`congr 1`**：目標是 `det n X = det n Y` 時，`congr 1` 把它化成 `X = Y`。

## 小結

本章把第 50 章「形式」的特徵多項式和大家熟悉的「代數」版本接上：`χ_A(λ) = det(λI − A)`，並證明 `χ_A` 是首一的 `n` 次多項式。技術核心是「截斷求值在次數夠低時保持乘法」，讓代值可以一路穿過行列式的遞迴定義。第 201 章（`Eigen`）會結合代數基本定理（`FTA`），用本章結果討論特徵值的存在。
