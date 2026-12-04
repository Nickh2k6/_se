# 第 48 章　Adjugate：任意列的 Laplace 展開與伴隨矩陣

> 原始檔：`Minilib/Adjugate.lean`（約 163 行）　依賴：`DetMul`（第 47 章）　新增公理：無

## 本章重點

這一章把第 46 章（`Det`）只能「沿第 0 列」展開的行列式，推廣成**可以沿任意一列展開**（`det_laplace_row`），接著定義**伴隨矩陣**（adjugate，又叫古典伴隨，記作 `adj A`）並證明線性代數裡最有名的恆等式之一：

$$A \cdot \operatorname{adj} A = \det A \cdot I \quad（\texttt{mul\_adj}）$$

最後，在「域」（field，可以做除法的代數結構，例如有理數、實數）上推出：**矩陣 `A` 有右反矩陣 ⇔ `det A ≠ 0`**（`exists_right_inv_iff`），而且反矩陣可以明確寫成 `(det A)⁻¹ · adj A`。整章**沒有用任何公理**，只靠第 47 章（`DetMul`）的「多線性、交錯函數」理論。下一章（`Transpose`）會補上「沿行展開」與 `adj A · A = det A · I`。

> 名詞提醒：本書跟原始碼一樣採台灣用法——**列（row）是橫的、行（column）是直的**。`A i j` 是第 `i` 列、第 `j` 行的元素；`A i` 是整個第 `i` 列（一個 `Fin n → R` 的函式）。

## 數學背景

### 行列式的 Laplace 展開

第 46 章把行列式**定義**成沿第 0 列展開（餘因子展開）：

$$\det A = \sum_j (-1)^{j} A_{0j} \det(M_{0j})$$

其中 `M₀ⱼ` 是「刪掉第 0 列、第 `j` 行」後剩下的 `(n)×(n)` 子矩陣（minor，子式）。課本上會告訴你：其實沿**任何一列 `i`** 展開都可以，只是符號要變成 `(−1)^{i+j}`：

$$\det A = \sum_j (-1)^{i+j} A_{ij} \det(M_{ij})$$

紙筆證明的想法（也正是本章 Lean 證明的路線）：

1. **把第 `i` 列搬到最上面**。做法是讓第 `i` 列依序跟上面的列一路交換上去，總共交換 `i` 次；行列式每交換一次兩列就變號一次，所以總共乘上 `(−1)^i`。
2. 搬上去之後，就可以用定義（沿第 0 列展開）。
3. 但直接展開會有點亂，所以本章用了更乾淨的方式：先把第 `i` 列寫成標準基底的線性組合 `Aᵢ = Σⱼ Aᵢⱼ eⱼ`（`eⱼ` 是第 `j` 個位置為 1、其他為 0 的列向量），利用「行列式對每一列都是線性的」把問題拆成 `n+1` 個「第 `i` 列剛好是 `eⱼ`」的行列式，每一個都只剩一項。

### 伴隨矩陣與 `A · adj A = det A · I`

伴隨矩陣的定義是「餘因子矩陣的轉置」：

$$(\operatorname{adj} A)_{ij} = (-1)^{i+j}\det(M_{ji})$$

注意下標是 `ji`（轉置過了）。為什麼 `A · adj A = det A · I`？看第 `(i,k)` 個元素：

$$(A\cdot \operatorname{adj}A)_{ik} = \sum_j A_{ij}(-1)^{j+k}\det(M_{kj})$$

這正好是「**把 `A` 的第 `k` 列換成第 `i` 列**之後，沿第 `k` 列做 Laplace 展開」的式子（因為刪掉第 `k` 列以後，第 `k` 列原本是什麼已經不重要了）。

- 若 `i = k`：換了等於沒換，結果就是 `det A`。
- 若 `i ≠ k`：新矩陣的第 `i` 列和第 `k` 列一模一樣，行列式是 0。

所以對角線是 `det A`，其他是 0，即 `det A · I`。

### 小例子（2×2）

`A = [[a, b], [c, d]]`，則 `adj A = [[d, −b], [−c, a]]`，`A · adj A = [[ad − bc, 0], [0, ad − bc]]`。第 45 章（`Matrix`）已經有 2×2 版本 `mul_adj2`，本章是任意大小的版本。

### 反矩陣

在域上，若 `det A ≠ 0`，把上式兩邊乘以 `(det A)⁻¹` 就得到 `A · ((det A)⁻¹ adj A) = I`。反過來，若 `A · B = I`，由第 47 章的乘法性 `det(AB) = det A · det B` 得 `det A · det B = 1`，所以 `det A` 不可能是 0。

## 定義與符號

### `rowsUp`：把第 `i` 列移到最上面

```lean
/-- 第 `i` 列移到最上面，其餘列依原順序排在後面。 -/
def rowsUp {n : Nat} (i : Fin (n + 1)) (A : Mat (n + 1) R) : Mat (n + 1) R :=
  fun r => A (Fin.cases i (skip i) r)
```

- `Mat (n + 1) R` 是 `(n+1)×(n+1)` 矩陣，本質是函式 `Fin (n+1) → Fin (n+1) → R`（第 45 章）。
- `Fin.cases i (skip i) r`：對列編號 `r` 分情況——`r = 0` 時取 `i`；`r = r' + 1` 時取 `skip i r'`。
- `skip i r'`（第 46 章）是「跳過 `i` 的編號」：`r' < i` 時是 `r'`，否則是 `r' + 1`。
- 所以新矩陣第 0 列是原本第 `i` 列，第 1、2、… 列依序是原本「除了第 `i` 列以外」的各列。

第 47 章有一個特例 `moveRow j`（對單位矩陣做同樣的事），本章用 `moveRow_eq_rowsUp` 說明它就是 `rowsUp j one`，證明只要 `rfl`（兩邊按定義展開就相同）。

### `minorRC`：刪掉任意一列、一行的子式

```lean
/-- 刪去第 `i` 列與第 `j` 行的子式。 -/
def minorRC {n : Nat} (A : Mat (n + 1) R) (i j : Fin (n + 1)) : Mat n R :=
  fun r c => A (skip i r) (skip j c)
```

第 46 章的 `minor A j` 只能刪第 0 列；`minorRC A i j` 可以刪第 `i` 列。新矩陣的 `(r, c)` 元素就是原矩陣跳過第 `i` 列、第 `j` 行之後的第 `r` 列、第 `c` 行。

### `adj`：伴隨矩陣

```lean
/-- **伴隨矩陣**：`adj A i j = (−1)^{i+j} det(Mⱼᵢ)`（餘因子矩陣的轉置）。 -/
def adj {n : Nat} (A : Mat (n + 1) R) : Mat (n + 1) R :=
  fun i j => npow (-1 : R) j.val * npow (-1 : R) i.val * det n (minorRC A j i)
```

- `npow (-1 : R) k` 是 `(−1)^k`。本庫不用 `^`，而是自己定義的 `npow`（第 3 章 `Algebra`）。
- 注意符號拆成 `(−1)^j · (−1)^i` 兩個因子相乘，而不是 `(−1)^{i+j}`——這樣在證明中比較好跟 Laplace 展開對齊（兩者相等由第 46 章的 `npow_neg_one_add` 保證）。
- `minorRC A j i`：下標反過來，這就是「轉置」。

### 兩個「包裝」定理

```lean
theorem det_multilinear (n : Nat) : Multilinear (det (R := R) n) := det_update_row n

theorem det_alternating (n : Nat) : Alternating (det (R := R) n) := det_eq_zero_of_rows_eq n
```

第 47 章定義了兩個性質：`Multilinear D`（`D` 對每一列都是線性的）與 `Alternating D`（只要有兩列相同，`D` 就是 0）。這兩行只是把第 46 章已證的 `det_update_row`、`det_eq_zero_of_rows_eq` 重新包裝成這兩個名字，方便呼叫 `Multilinear.sum`、`Multilinear.swap` 等通用引理。

## 招牌定理精講

### 定理：`Matrix.det_laplace_row`

- **Lean 敘述**：

```lean
theorem det_laplace_row {n : Nat} (A : Mat (n + 1) R) (i : Fin (n + 1)) :
    det (n + 1) A = sumFin (n + 1)
      (fun j => npow (-1 : R) i.val * npow (-1 : R) j.val * (A i j * det n (minorRC A i j))) := by
```

- **白話翻譯**：
  - `R` 是任意交換環（`CommRing`，有加減乘、乘法可交換，例如整數、實數、多項式）。
  - `A` 是 `(n+1)×(n+1)` 矩陣，`i` 是任一列的編號。
  - `sumFin (n + 1) f` 是 `f 0 + f 1 + … + f n`（第 45 章）。
  - 定理：`det A = Σⱼ (−1)^i (−1)^j Aᵢⱼ det(Mᵢⱼ)`，也就是**沿第 `i` 列展開行列式**。

- **證明思路**：
  1. 把第 `i` 列寫成 `Σⱼ Aᵢⱼ eⱼ`（`eⱼ` 是單位矩陣的第 `j` 列）。
  2. 行列式對第 `i` 列線性，所以 `det A = Σⱼ Aᵢⱼ · det(把第 `i` 列換成 `eⱼ` 的矩陣)`。
  3. 每一個「第 `i` 列是 `eⱼ`」的行列式等於 `(−1)^i (−1)^j det(Mᵢⱼ)`（輔助定理 `det_updateRow_one`）。

  而 `det_updateRow_one` 本身的想法是：把第 `i` 列（現在是 `eⱼ`）搬到最上面（乘 `(−1)^i`），再沿第 0 列展開；第 0 列只有第 `j` 個位置是 1，所以只剩一項 `(−1)^j det(M)`，而那個子式恰好就是 `Mᵢⱼ`。

- **Lean 證明逐段解說**：

先看主定理本身，非常短：

```lean
  have e : det (n + 1) A = det (n + 1)
      (updateRow A i (fun k => sumFin (n + 1) (fun j => A i j * (one : Mat (n + 1) R) j k))) := by
    rw [← row_eq_sum, updateRow_self]
```

`e` 對應第 1 步。`row_eq_sum`（第 47 章）說任一列向量 `v = fun k => Σⱼ vⱼ · one j k`；`updateRow A i (A i) = A`（`updateRow_self`，把第 `i` 列換成它自己等於沒換）。從右往左改寫（`←`）就把右邊變回 `det A`。

```lean
  rw [e, (det_multilinear (n + 1)).sum A i (n + 1) (fun j => A i j) (fun j => (one : Mat (n + 1) R) j)]
  apply sumFin_congr; intro j
  rw [det_updateRow_one]; grind
```

`Multilinear.sum`（第 47 章）就是第 2 步：某一列是 `Σⱼ cⱼ uⱼ` 時，`D(…) = Σⱼ cⱼ D(…uⱼ…)`。之後 `sumFin_congr` 說「兩個和的每一項都相等，則和相等」，於是只要逐項比較：用 `det_updateRow_one` 改寫後，剩下的是環上的乘法重排，交給 `grind`（Lean core 的自動化 tactic，這裡負責交換律、結合律的整理）。

真正的工作在輔助定理 `det_updateRow_one`：

```lean
theorem det_updateRow_one {n : Nat} (A : Mat (n + 1) R) (i j : Fin (n + 1)) :
    det (n + 1) (updateRow A i ((one : Mat (n + 1) R) j))
      = npow (-1 : R) i.val * npow (-1 : R) j.val * det n (minorRC A i j) := by
  have h := (det_multilinear (n + 1)).rowsUp_eq (det_alternating (n + 1))
    (updateRow A i ((one : Mat (n + 1) R) j)) i.val i.isLt
```

`h`：用 `Multilinear.rowsUp_eq`（見下面「其他定理」），得到 `det(rowsUp i B) = (−1)^i det B`，其中 `B` 是把第 `i` 列換成 `eⱼ` 的矩陣。

```lean
  have h0 : det (n + 1) (rowsUp i (updateRow A i ((one : Mat (n + 1) R) j)))
      = npow (-1 : R) j.val * det n (minorRC A i j) := by
    show sumFin (n + 1) (fun k => npow (-1 : R) k.val * (updateRow A i (one j) i k
      * det n (minor (rowsUp i (updateRow A i (one j))) k))) = _
    rw [updateRow_same]
```

`h0`：搬上去之後沿第 0 列展開。`show` 把目標換成「依定義展開後」的樣子（第 46 章 `det` 的定義就是這個 `sumFin`）。`updateRow_same` 把「第 `i` 列」化簡成 `one j`。

```lean
    have hm : minor (rowsUp i (updateRow A i ((one : Mat (n + 1) R) j))) j = minorRC A i j := by
      funext r c; show updateRow A i _ (skip i r) _ = _; rw [updateRow_ne A (skip_ne i r)]; rfl
```

`hm`：搬上去後的矩陣刪第 0 列、第 `j` 行，恰好等於原矩陣刪第 `i` 列、第 `j` 行。關鍵是 `skip i r ≠ i`（`skip_ne`），所以那些列沒被 `updateRow` 改到。

```lean
    rw [← hm, ← sumFin_ite (n + 1) j (fun k => npow (-1 : R) k.val
      * det n (minor (rowsUp i (updateRow A i ((one : Mat (n + 1) R) j))) k))]
    apply sumFin_congr; intro k
    show _ * ((if j = k then 1 else 0) * _) = _
    by_cases hk : j = k
    · subst hk; simp
    · rw [ite_eq_right hk, ite_eq_right hk]; grind
```

`sumFin_ite` 說「`Σₖ (if j = k then xₖ else 0) = xⱼ`」——把「只剩一項」改寫成「其他項都是 0 的總和」，然後逐項比較：`one j k` 按定義就是 `if j = k then 1 else 0`，分 `j = k`、`j ≠ k` 兩種情況處理。

```lean
  rw [show (⟨i.val, i.isLt⟩ : Fin (n + 1)) = i from rfl, h0] at h
  have := npow_neg_one_mul_self (R := R) i.val
  grind
```

最後把 `h0` 代進 `h`：`(−1)^j det(Mᵢⱼ) = (−1)^i · det B`。兩邊乘 `(−1)^i`，用 `(−1)^i · (−1)^i = 1`（`npow_neg_one_mul_self`），`grind` 就能解出 `det B = (−1)^i (−1)^j det(Mᵢⱼ)`。

### 定理：`Matrix.mul_adj`

- **Lean 敘述**：

```lean
theorem mul_adj {n : Nat} (A : Mat (n + 1) R) : A * adj A = smul (det (n + 1) A) one := by
```

- **白話翻譯**：對任意交換環 `R` 上的 `(n+1)×(n+1)` 矩陣 `A`，`A` 乘上它的伴隨矩陣，等於 `det A` 倍的單位矩陣（`smul c M` 是純量乘法 `c · M`）。

- **證明思路**：比較第 `(i, k)` 個元素。左邊 `Σⱼ Aᵢⱼ (adj A)ⱼₖ` 正好是「把第 `k` 列換成第 `i` 列的矩陣」沿第 `k` 列展開。`i = k` 時就是 `det A`；`i ≠ k` 時有兩列相同，行列式為 0。

- **Lean 證明逐段解說**：

```lean
  apply ext; intro i k
  -- 第 `k` 列換成第 `i` 列，沿第 `k` 列展開
  have hL := det_laplace_row (updateRow A k (A i)) k
```

`ext`（第 45 章）：兩矩陣每個元素相等就相等。`hL` 是對新矩陣 `updateRow A k (A i)`（第 `k` 列換成 `A` 的第 `i` 列）沿第 `k` 列展開。

```lean
  have hm : ∀ j, minorRC (updateRow A k (A i)) k j = minorRC A k j := fun j => by
    funext r c; show updateRow A k _ (skip k r) _ = _; rw [updateRow_ne A (skip_ne k r)]; rfl
  simp only [hm, updateRow_same] at hL
```

`hm`：刪掉第 `k` 列以後，換沒換第 `k` 列都一樣——子式相同。`simp only [...] at hL` 把 `hL` 裡的子式和第 `k` 列都化簡掉。

```lean
  rw [mul_apply]
  show _ = det (n + 1) A * (if i = k then 1 else 0)
  have hsum : sumFin (n + 1) (fun j => A i j * adj A j k) = det (n + 1) (updateRow A k (A i)) := by
    rw [hL]; apply sumFin_congr; intro j; show A i j * (_ * _ * _) = _; grind
  rw [hsum]
```

`mul_apply` 展開矩陣乘法的第 `(i,k)` 元素；右邊按定義是 `det A · (if i = k then 1 else 0)`。`hsum` 把左邊辨認成新矩陣的行列式（逐項比較，`adj A j k` 展開後的三個因子用 `grind` 重排）。

```lean
  by_cases hik : i = k
  · subst hik; rw [updateRow_self, ite_eq_left rfl]; grind
  · rw [ite_eq_right hik, det_alternating (n + 1) _ i k hik
      (by rw [updateRow_ne A hik, updateRow_same])]; grind
```

分兩種情況：
- `i = k`：`updateRow A i (A i) = A`，右邊的 `if` 取 1，兩邊都是 `det A`。
- `i ≠ k`：右邊 `if` 取 0；左邊用 `det_alternating`——新矩陣的第 `i` 列（沒被改，還是 `A i`）和第 `k` 列（被換成 `A i`）相同，所以行列式是 0。

### 定理：`Matrix.exists_right_inv_iff`

- **Lean 敘述**：

```lean
theorem exists_right_inv_iff {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F) :
    (∃ B, A * B = one) ↔ det (n + 1) A ≠ 0 := by
```

- **白話翻譯**：`F` 是域（第 3 章的 `Field`：交換環再加上「非零元素有乘法反元素」`inv`）。對 `F` 上的方陣 `A`：**存在 `B` 使 `A · B = I`，若且唯若 `det A ≠ 0`**。

- **證明思路**：
  - (⇒) 若 `AB = I`，取行列式得 `det A · det B = det I = 1`。如果 `det A = 0`，就會得到 `0 = 1`，矛盾。
  - (⇐) 若 `det A ≠ 0`，取 `B = (det A)⁻¹ · adj A`，由 `mul_adj` 得 `AB = (det A)⁻¹ det A · I = I`。

- **Lean 證明逐段解說**：

這個定理靠兩個前置定理：

```lean
theorem mul_inv {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F) (h : det (n + 1) A ≠ 0) :
    A * smul (Field.inv (det (n + 1) A)) (adj A) = one := by
  rw [mul_smul, mul_adj, smul_smul, mul_comm, Field.mul_inv_cancel _ h, one_smul]
```

一串改寫：`A · (c · M) = c · (A · M)`（`mul_smul`）→ 代入 `mul_adj` → `c · (d · I) = (c·d) · I`（`smul_smul`）→ 交換乘法 → `d · d⁻¹ = 1`（`Field.mul_inv_cancel`，需要 `d ≠ 0`）→ `1 · I = I`（`one_smul`）。

```lean
theorem det_mul_eq_one {n : Nat} {A B : Mat n R} (h : A * B = one) : det n A * det n B = 1 := by
  rw [← det_mul, h, det_one]
```

用第 47 章的招牌定理 `det_mul`（`det(AB) = det A · det B`）倒過來改寫，再代入 `AB = I` 與 `det I = 1`。注意這個在任意交換環上都成立。

主定理：

```lean
  constructor
  · rintro ⟨B, hB⟩ h0
    have := det_mul_eq_one hB
    rw [h0, Ring.zero_mul] at this
    exact zero_ne_one this
  · intro h; exact ⟨_, mul_inv A h⟩
```

- `constructor` 把 `↔` 拆成兩個方向。
- (⇒) `rintro ⟨B, hB⟩ h0`：一口氣拆開「存在 `B`」並引入 `det A = 0` 的假設 `h0`（因為 `≠` 就是「`= 0` 推出矛盾」）。代入後得 `0 · det B = 1`，化簡成 `0 = 1`，與 `zero_ne_one` 矛盾。
- (⇐) 直接給出 `mul_inv A h` 這個見證。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `moveRow_eq_rowsUp` | 第 47 章的置換矩陣 `moveRow j` 就是 `rowsUp j one` | `rfl`，按定義相同 |
| `Multilinear.rowsUp_eq` | 多線性交錯的 `D` 滿足 `D(rowsUp k A) = (−1)^k D(A)` | 對 `k` 歸納：`rowsUp (k+1) A` 交換第 0 與第 `k+1` 列就是 `rowsUp k A`，交換一次變號一次（`Multilinear.swap`） |
| `npow_neg_one_mul_self` | `(−1)^i · (−1)^i = 1` | 對 `i` 歸納，配合 `npow_neg_one_succ` 與 `grind` |
| `det_multilinear`、`det_alternating` | `det` 是多線性、交錯的 | 直接引用第 46 章的 `det_update_row`、`det_eq_zero_of_rows_eq` |
| `det_updateRow_one` | 第 `i` 列換成 `eⱼ` 時 `det = (−1)^i (−1)^j det(Mᵢⱼ)` | 搬到最上面後沿第 0 列展開，只剩一項（見上方精講） |
| `mul_inv` | 域上 `det A ≠ 0` ⇒ `A · ((det A)⁻¹ adj A) = I` | 一串 `rw` 改寫 |
| `det_mul_eq_one` | `AB = I` ⇒ `det A · det B = 1`（任意交換環） | `det_mul` 倒過來改寫 |

`Multilinear.rowsUp_eq` 的證明幾乎是把第 47 章 `Multilinear.moveRow_eq` 的證明逐字複製，只把 `one` 換成任意矩陣 `A`。它的歸納步驟需要驗證 `swapRows (rowsUp (k+1) A) 0 (k+1) = rowsUp k A`，對每一列 `i` 分成「`i = 0`」「`i = k+1`」「其他」三種情況，最後用 `split <;> split <;> omega` 處理 `skip` 裡面的 `if` 與自然數大小比較。

## 本章值得注意的 Lean 寫法

- **對參數做結構遞迴的定理**：`Multilinear.rowsUp_eq` 寫成
  ```lean
    ∀ (k : Nat) (hk : k < n + 1), D (rowsUp ⟨k, hk⟩ A) = npow (-1 : R) k * D A
    | 0, _ => by ...
    | k + 1, hk => by ...
  ```
  這是用「模式匹配」寫歸納法：`| 0, _ =>` 是基底情況，`| k + 1, hk =>` 是歸納步驟，步驟裡可以直接呼叫 `Multilinear.rowsUp_eq hD hA A k (by omega)` 當作歸納假設（Lean 會檢查 `k` 比 `k+1` 小，確保遞迴會停）。
- **`⟨k, hk⟩ : Fin (n+1)`**：`Fin m` 的元素是一個自然數加上「它小於 `m`」的證明，用角括號組起來。`i.val` 取出數值、`i.isLt` 取出證明。
- **`Fin.cases`**：對 `Fin (n+1)` 的元素分「是 0」和「是某個 `r'` 的後繼 `r'.succ`」兩種情況，類似 Python 的 `if r == 0: ... else: ...`，但後者還會拿到 `r' = r - 1`。在證明裡也能寫 `cases i using Fin.cases with | zero => ... | succ i => ...`。
- **`show`**：把目標改寫成一個「按定義相等」的形式，讓後面的 `rw` 可以匹配。本章大量用它來「手動展開定義」，例如把 `det (n+1) X` 換成 `sumFin …` 的樣子。
- **`funext r c`**：要證明兩個函式（這裡是矩陣）相等，就證明它們在每個輸入 `r c` 上的值相等。
- **`(R := R)`**：具名引數，明確告訴 Lean 某個隱式參數 `R` 要填什麼，避免它猜不出來。
- **`rintro ⟨B, hB⟩ h0`**：`intro` 加上拆解；一次把 `∃ B, …` 拆成 `B` 與 `hB`。
- **`subst hk`**：有假設 `hk : j = k` 時，把所有 `k` 替換成 `j`（或反之），消掉一個變數。
- **`ite_eq_left` / `ite_eq_right`**：化簡 `if … then … else …`；在條件成立／不成立時分別取左／右分支。
- **`split <;> split <;> omega`**：`split` 把目標中的 `if` 拆成兩個分支，`<;>` 表示「對前一步產生的所有子目標都執行後面的指令」，最後全部交給 `omega`（自然數線性算術自動化）。

## 小結

本章把行列式的展開從「只能沿第 0 列」推廣到「任意一列」，再用這個工具定義伴隨矩陣、證明 `A · adj A = det A · I`，並在域上得到「有右反矩陣 ⇔ 行列式非零」。所有論證都只用到第 47 章的「多線性 + 交錯」兩個性質，非常乾淨。直接用到本章的是第 49 章（`Transpose`），它會證明 `det Aᵀ = det A`，進而得到沿行展開與 `adj A · A = det A · I`；之後第 50 章（`CayleyHamilton`）的 Cayley–Hamilton 定理也是建立在伴隨矩陣恆等式之上。
