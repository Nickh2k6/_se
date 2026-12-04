# 第 49 章　Transpose：行列式的轉置不變與沿行展開

> 原始檔：`Minilib/Transpose.lean`（約 289 行）　依賴：`Adjugate`（第 48 章）　新增公理：無

## 本章重點

本章證明線性代數的基本事實 **`det Aᵀ = det A`**（`det_transpose`，轉置不改變行列式），並由它推出一連串「把列的結論搬到行」的推論：

- 行列式對每一**行**都線性（`det_updateCol`）；
- 兩**行**相同 ⇒ 行列式為 0（`det_eq_zero_of_cols_eq`）；交換兩**行** ⇒ 變號（`det_swapCols`）；
- **沿任意一行做 Laplace 展開**（`det_laplace_col`）；
- **`adj A · A = det A · I`**（`adj_mul`，第 48 章只證了 `A · adj A`）；
- 域上**右反矩陣也是左反矩陣**：`AB = I ⇒ BA = I`（`mul_eq_one_comm`）。

全章**零公理**，適用於任意交換環。關鍵技巧是第 47 章的「唯一性定理」：任何對列多線性且交錯的函數，都等於 `det A` 乘上常數。

> 名詞提醒：**列（row）是橫的、行（column）是直的**。`Aᵀ`（transpose，轉置）是把矩陣沿對角線翻過來：`(Aᵀ)ᵢⱼ = Aⱼᵢ`，所以 `A` 的列變成 `Aᵀ` 的行。

## 數學背景

### 為什麼 `det Aᵀ = det A` 不是顯然的？

本庫的行列式是**沿第 0 列遞迴展開**定義的（第 46 章）。這個定義對「列」很友善：第 46、47 章已經證明它對每一列線性、兩列相同就是 0、交換兩列變號。但「行」的性質就要另外證。

### 證明策略：用唯一性

第 47 章（`DetMul`）有一個很強的定理 `eq_det_mul_one`：

> 若 `D : 矩陣 → R` 對每一列都線性（Multilinear）、且兩列相同時為 0（Alternating），則 `D(A) = det A · D(I)`。

現在令 `D(A) = det(Aᵀ)`。
- `A` 的第 `r` 列 = `Aᵀ` 的第 `r` 行。所以「`D` 對 `A` 的列線性」⇔「`det` 對行線性」。
- 「`A` 有兩列相同」⇔「`Aᵀ` 有兩行相同」。所以「`D` 交錯」⇔「兩行相同時 `det = 0`」。

只要證出這兩個「行」的性質，就得到 `det Aᵀ = det A · det(Iᵀ) = det A · 1 = det A`。

### 行的兩個性質怎麼證？

**行線性**：沿第 0 列展開，`det A = Σⱼ (−1)^j A₀ⱼ det(M₀ⱼ)`。若只改第 `c` 行：
- `j = c` 那一項：`A₀c` 線性地變化，而子式 `M₀c` 剛好刪掉了第 `c` 行，不受影響。
- `j ≠ c` 的項：`A₀ⱼ` 不變，子式 `M₀ⱼ` 裡仍含有（被刪了一個元素的）第 `c` 行，用**歸納假設**即可。

**相鄰兩行相同 ⇒ 0**：設第 `p`、`p+1` 兩行相同。展開後：
- `j ∉ {p, p+1}` 的項：子式裡這兩行仍相鄰且相同，由歸納假設為 0。
- `j = p` 與 `j = p+1` 兩項：`A₀ₚ = A₀,ₚ₊₁`，兩個子式 `M₀ₚ = M₀,ₚ₊₁`（刪掉兩相同行中的哪一條都一樣），但符號 `(−1)^p` 與 `(−1)^{p+1}` 相反，所以**兩項相消**。

為什麼先證「相鄰」？因為只有相鄰時，刪掉其中一行後剩下的子式才完全一樣。原始碼註解特別提到「不用 `2S = 0 ⇒ S = 0`」：常見的課本證法是先證「交換兩行變號」，再說「兩行相同時交換後不變，所以 `det = −det`，`2 det = 0`，`det = 0`」。但在像 `ℤ/2ℤ` 這種 `2 = 0` 的環裡，這一步是錯的！本章的寫法直接證「為 0」，所以對**所有**交換環都成立。

**任意兩行相同 ⇒ 0**：若第 `p`、`q` 行相同（`q > p+1`），把第 `q` 行和它左邊那一行交換（交換相鄰兩行會變號，這也要先證：`det_swapCols_adj`），相同的兩行距離就縮短 1；重複下去直到相鄰。

### 推論

- 沿第 `j` 行展開 = 對 `Aᵀ` 沿第 `j` 列展開（第 48 章），再把子式轉置回來。
- `adj A · A`：對 `Aᵀ` 用第 48 章的 `Aᵀ · adj(Aᵀ) = det(Aᵀ) · I`，再整個轉置。
- `AB = I ⇒ BA = I`：先由第 48 章知 `det A ≠ 0`；在 `AB = I` 左邊乘 `adj A` 得 `det A · B = adj A`，因此 `det A · (BA) = adj A · A = det A · I`，兩邊除以 `det A`。

## 定義與符號

```lean
/-- 把第 `c` 行換成 `u`。 -/
def updateCol {n : Nat} (A : Mat n R) (c : Fin n) (u : Fin n → R) : Mat n R :=
  fun i k => if k = c then u i else A i k
```

`updateCol A c u`：第 `c` 行換成向量 `u`（第 `i` 個元素是 `u i`），其餘不變。對應第 46 章對列的 `updateRow`。

```lean
/-- 交換第 `p`、`q` 行。 -/
def swapCols {n : Nat} (A : Mat n R) (p q : Fin n) : Mat n R :=
  fun i k => if k = p then A i q else if k = q then A i p else A i k
```

`swapCols A p q`：交換第 `p`、`q` 兩行。對應第 46 章的 `swapRows`。

本章也大量使用第 46 章的兩個「編號轉換」函式：
- `skip j k`：在 `0..n` 中跳過 `j` 的第 `k` 個編號（`k < j` 時是 `k`，否則 `k+1`）。子式 `minor A j` 的第 `c` 行就是原矩陣的第 `skip j c` 行。
- `unskip j l`：`skip j` 的反函數（`l ≠ j` 時），`l < j` 時是 `l`，否則是 `l − 1`。用來回答「原矩陣第 `l` 行在刪掉第 `j` 行後變成第幾行」。

## 招牌定理精講

### 定理：`Matrix.det_eq_zero_of_adj_cols`

- **Lean 敘述**：

```lean
theorem det_eq_zero_of_adj_cols : ∀ (n : Nat) (A : Mat n R) (p q : Fin n), q.val = p.val + 1 →
    (∀ i, A i p = A i q) → det n A = 0
```

- **白話翻譯**：對任意 `n×n` 矩陣 `A` 與兩個行編號 `p`、`q`，若 `q = p + 1`（相鄰），且每一列 `i` 都有 `Aᵢₚ = Aᵢq`（兩行完全相同），則 `det A = 0`。

- **證明思路**：對 `n` 歸納。`n = 0, 1` 時根本不可能有兩個相鄰的行，矛盾。`n = m + 2` 時沿第 0 列展開，把總和拆成「第 `p` 項 + 第 `q` 項 + 其餘」；其餘每項的子式仍有相鄰相同的兩行，由歸納假設為 0；第 `p`、`q` 兩項係數相同、子式相同、符號相反，相消。

- **Lean 證明逐段解說**：

```lean
  | 0, _, p, _, _, _ => p.elim0
  | 1, _, p, q, hpq, _ => absurd hpq (by have := q.isLt; omega)
```

基底情況。`Fin 0` 沒有元素，`p.elim0` 直接結束（「從空集合中取出元素」本身就是矛盾）。`n = 1` 時 `q < 1` 所以 `q = 0`，不可能等於 `p + 1`；`absurd` 由「`hpq` 成立」與「`hpq` 不成立」推出任何目標。

```lean
  | m + 2, A, p, q, hpq, h => by
    have hne : p ≠ q := fun e => by rw [e] at hpq; omega
    have hrest : ∀ k, k ≠ p → k ≠ q → det (m + 1) (minor A k) = 0 := fun k hkp hkq =>
      det_eq_zero_of_adj_cols (m + 1) _ (unskip k p) (unskip k q) (unskip_adj hpq hkp hkq)
        (fun i => by
          show A i.succ (skip k (unskip k p)) = A i.succ (skip k (unskip k q))
          rw [skip_unskip (Ne.symm hkp), skip_unskip (Ne.symm hkq)]; exact h _)
```

`hrest`：對 `k ∉ {p, q}`，子式 `M₀ₖ` 的行列式為 0。這是**遞迴呼叫自己**（歸納假設），在子式裡相同的兩行編號變成 `unskip k p` 和 `unskip k q`，引理 `unskip_adj` 保證它們仍然相鄰；而子式這兩行的內容，經 `skip_unskip`（`skip k (unskip k l) = l`）化簡，就是原矩陣第 `p`、`q` 行，所以相同。

```lean
    have hm : minor A p = minor A q := by
      funext i c; show A i.succ (skip p c) = A i.succ (skip q c)
      by_cases hc : c.val = p.val
      · have e1 : skip p c = q := Fin.ext (by rw [skip_val]; split <;> omega)
        have e2 : skip q c = p := Fin.ext (by rw [skip_val]; split <;> omega)
        rw [e1, e2, h]
      · congr 1; apply Fin.ext; rw [skip_val, skip_val]; split <;> split <;> omega
    have hs : npow (-1 : R) q.val = -npow (-1 : R) p.val := by rw [hpq, npow_neg_one_succ]
```

`hm`：刪第 `p` 行與刪第 `q` 行得到同一個子式。逐元素比：子式第 `c` 行若剛好落在 `p` 的位置（`c = p`），一邊取原第 `q` 行、一邊取原第 `p` 行，兩者相同（`h`）；其他位置兩邊取的是同一行（用 `omega` 驗證 `skip` 的值相等）。`hs`：`(−1)^q = −(−1)^p`。

```lean
    show sumFin (m + 2) _ = 0
    rw [sumFin_split2 m _ hne]
    have hz : sumFin m (fun s => npow (-1 : R) (skip p (skip (unskip p q) s)).val
        * (A 0 (skip p (skip (unskip p q) s)) * det (m + 1) (minor A (skip p (skip (unskip p q) s))))) = 0 := by
      rw [← sumFin_zero m]; apply sumFin_congr; intro s
      rw [hrest _ (skip_ne _ _) (skip_skip_ne p q s)]; grind
    rw [hz, hm, hs, h 0]; grind
```

`sumFin_split2` 把 `m+2` 項的總和拆成「第 `p` 項 + 第 `q` 項 + 其餘 `m` 項」（其餘項的編號寫成 `skip p (skip (unskip p q) s)`，意思是「同時跳過 `p` 和 `q`」）。`hz`：其餘每項都因 `hrest` 而為 0。最後代入 `hm`、`hs`、`A₀ₚ = A₀q`，剩下 `(−1)^p a d + (−(−1)^p) a d + 0 = 0`，`grind` 完成。

### 定理：`Matrix.det_transpose`

- **Lean 敘述**：

```lean
theorem det_transpose (n : Nat) (A : Mat n R) : det n (transpose A) = det n A := by
```

- **白話翻譯**：任意交換環上任意 `n×n` 矩陣，轉置後行列式不變。

- **證明思路**：令 `D(A) = det(Aᵀ)`。證明 `D` 多線性（用行線性 `det_updateCol`）、交錯（用兩行相同 ⇒ 0 `det_eq_zero_of_cols_eq`），由唯一性 `D(A) = det A · D(I) = det A · det(Iᵀ) = det A`。

- **Lean 證明逐段解說**：

```lean
  have hlin : Multilinear (fun A : Mat n R => det n (transpose A)) := fun A r c u v => by
    show det n (transpose _) = c * det n (transpose _) + det n (transpose _)
    rw [transpose_updateRow, transpose_updateRow, transpose_updateRow]
    exact det_updateCol n _ r c u v
```

`Multilinear D` 的定義是 `∀ A r c u v, D(updateRow A r (c·u + v)) = c·D(updateRow A r u) + D(updateRow A r v)`。這裡用 `fun A r c u v => …` 直接給出證明。`transpose_updateRow` 說「改第 `r` 列再轉置 = 轉置後改第 `r` 行」，於是化成 `det_updateCol`。

```lean
  have halt : Alternating (fun A : Mat n R => det n (transpose A)) := fun A p q hpq h =>
    det_eq_zero_of_cols_eq n _ hpq (fun i => congrFun h i)
```

`Alternating D`：若 `A p = A q`（兩列相同，`h` 是兩個函式相等），則 `D A = 0`。`congrFun h i` 把「函式相等」轉成「在 `i` 上的值相等」，也就是 `Aᵀ` 第 `p`、`q` 行的第 `i` 個元素相等。

```lean
  rw [eq_det_mul_one n _ hlin halt A]
  show _ * det n (transpose one) = _
  rw [transpose_one, det_one]; grind
```

套用唯一性定理 `eq_det_mul_one`（第 47 章），目標變成 `det A · det(Iᵀ) = det A`。`transpose_one`（`Iᵀ = I`）、`det_one`（`det I = 1`），最後 `grind` 處理 `x · 1 = x`。

### 定理：`Matrix.mul_eq_one_comm`

- **Lean 敘述**：

```lean
theorem mul_eq_one_comm {F : Type} [Field F] {n : Nat} {A B : Mat (n + 1) F} (h : A * B = one) :
    B * A = one := by
```

- **白話翻譯**：在域 `F` 上，若方陣 `A`、`B` 滿足 `AB = I`，則也有 `BA = I`。也就是說，方陣的右反矩陣自動是左反矩陣。（這對無窮維的線性映射並不成立，所以它是真正需要證明的事。）

- **證明思路**：
  1. 由第 48 章 `exists_right_inv_iff`，`det A ≠ 0`。
  2. `adj A · (AB) = adj A`；左邊 = `(adj A · A) B = (det A · I) B = det A · B`。所以 `det A · B = adj A`。
  3. `det A · (BA) = (det A · B) A = adj A · A = det A · I`。
  4. 兩邊乘以 `(det A)⁻¹`。

- **Lean 證明逐段解說**：

```lean
  have hd : det (n + 1) A ≠ 0 := (exists_right_inv_iff A).mp ⟨B, h⟩
```

第 1 步：`.mp` 取 `↔` 的「左推右」方向，餵給它見證 `⟨B, h⟩`。

```lean
  have hB : smul (det (n + 1) A) B = adj A := by
    have := congrArg (adj A * ·) h
    simp only [← mul_assoc, adj_mul, smul_mul, Matrix.one_mul, Matrix.mul_one] at this
    exact this
```

第 2 步：`congrArg (adj A * ·) h` 在 `AB = I` 兩邊同時左乘 `adj A`（`(adj A * ·)` 是「把輸入左乘 `adj A`」的匿名函式）。然後 `simp only` 用結合律、`adj_mul`、`smul_mul`、`I·X = X`、`X·I = X` 化簡。

```lean
  have h2 : smul (det (n + 1) A) (B * A) = smul (det (n + 1) A) one := by
    rw [← smul_mul, hB, adj_mul]
  have := congrArg (smul (Field.inv (det (n + 1) A))) h2
  rwa [smul_smul, smul_smul, CommRing.mul_comm (Field.inv _), Field.mul_inv_cancel _ hd,
    one_smul, one_smul] at this
```

第 3 步 `h2`；第 4 步在兩邊作用 `(det A)⁻¹ ·`，再把 `c·(d·X) = (cd)·X`、`d⁻¹ d = 1`、`1·X = X` 一路改寫。`rwa` 是「`rw` 之後再 `assumption`（拿現有假設直接結束）」。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `minor_updateCol_same` | 改第 `c` 行後刪第 `c` 行 = 直接刪第 `c` 行 | 逐元素展開，`skip_ne` |
| `minor_updateCol` | 改第 `c` 行後刪第 `k ≠ c` 行 = 先刪再改子式的第 `unskip k c` 行 | 逐元素分兩種情況 |
| `det_updateCol` | **行列式對每一行線性** | 對 `n` 歸納（`0`、`1`、`m+2` 三種情況）；沿第 0 列展開後逐項比較，`k = c` 那項直接線性，其餘項用歸納假設 |
| `sumFin_split2` | `Σ t = t p + (t q + Σ 其餘)` | 兩次 `sumFin_skip` |
| `skip_skip_ne` | 「跳過 `p` 再跳過 `q`」得到的編號不等於 `q` | 套 `unskip` 回推 |
| `unskip_adj` | 刪掉 `k ∉ {p, p+1}` 之後，`p`、`p+1` 仍相鄰 | 展開 `unskip_val`，`split` 後 `omega` |
| `det_swapCols_adj` | **交換相鄰兩行，行列式變號** | 對 `n` 歸納；其餘項的子式也是相鄰兩行交換（歸納假設），第 `p`、`q` 兩項彼此互換位置且符號相反 |
| `det_eq_zero_of_cols_lt` | 若 `q = p + d + 1` 且兩行相同則 `det = 0` | 對距離 `d` 歸納：把第 `q` 行跟左鄰 `q−1` 交換（變號），距離減 1 |
| `det_eq_zero_of_cols_eq` | **任意兩行相同 ⇒ `det = 0`** | 依 `p < q` 或 `p > q` 呼叫上一個定理 |
| `transpose_updateRow` | `(updateRow A r w)ᵀ = updateCol Aᵀ r w` | 展開定義，`split <;> rfl` |
| `transpose_one` | `Iᵀ = I` | 逐元素，分 `i = j` 與否 |
| `det_swapCols` | 交換任意兩行（`p ≠ q`）變號 | 轉置成交換兩列，用第 46 章 `det_swapRows` |
| `det_laplace_col` | **沿第 `j` 行展開**：`det A = Σᵢ (−1)^i (−1)^j Aᵢⱼ det(Mᵢⱼ)` | 對 `Aᵀ` 沿第 `j` 列展開，子式 `minorRC Aᵀ j i = (minorRC A i j)ᵀ` 按定義成立（`rfl`） |
| `adj_transpose` | `adj(Aᵀ) = (adj A)ᵀ` | 逐元素，子式轉置後行列式不變 |
| `adj_mul` | **`adj A · A = det A · I`** | 對 `Aᵀ` 用 `mul_adj`，再整個取轉置（用 `transpose_mul`：`(XY)ᵀ = YᵀXᵀ`） |

## 本章值得注意的 Lean 寫法

- **多個基底的遞迴**：`det_updateCol` 用 `| 0, … | 1, … | m + 2, …` 三種模式。分出 `n = 1` 是因為歸納步驟需要用到 `minor_updateCol`，它要求矩陣至少 `2×2`（型別寫成 `Mat (n + 2) R`）。
- **`c.elim0`、`absurd`**：處理「不可能發生」的情況。`Fin 0` 是空的，`elim0` 可以證明任何東西；`absurd h hn` 由 `h` 與 `¬h` 證任何東西。
- **`omit [CommRing R] in`**：本檔開頭用 `variable {R : Type} [CommRing R]` 宣告了共用參數。有些引理（如 `minor_updateCol_same`）根本用不到環結構，`omit … in` 讓這一個定理不要帶上 `[CommRing R]` 這個多餘的前提。
- **`Fin.ext`**：兩個 `Fin` 元素相等 ⇔ 它們的數值 `.val` 相等。本章幾乎所有編號比較都是「先 `Fin.ext` 化成自然數，再 `rw [skip_val]` 把 `if` 展開，最後 `split <;> omega`」這個套路。
- **`congrArg f h` / `congrFun h x`**：從 `h : a = b` 得到 `f a = f b`；從函式相等 `h : f = g` 得到 `f x = g x`。
- **`(adj A * ·)`**：`·` 是匿名函式的佔位符，`(adj A * ·)` 等同 `fun X => adj A * X`。
- **`rcases Nat.lt_or_gt_of_ne hv with hlt | hlt`**：把「`a < b` 或 `a > b`」拆成兩個分支分別處理。
- **`rwa`**：`rw` 後接 `assumption`。
- **`let q' : Fin n := ⟨q.val - 1, by omega⟩`**：在證明中定義一個區域變數，這裡是「`q` 左邊那一行」。

## 小結

本章用「唯一性定理」優雅地證明了 `det Aᵀ = det A`：真正要動手的只有「行線性」與「兩行相同 ⇒ 0」兩個性質，而後者刻意避開了在特徵 2 環中會失效的「`2S = 0 ⇒ S = 0`」論證。有了轉置不變，沿行展開、`adj A · A = det A · I`、以及「右反矩陣即左反矩陣」都只是幾行的推論。在依賴關係上，下一章第 50 章（`CayleyHamilton`）`import` 了本章，因此本章是矩陣理論鏈（第 45～51 章）的一環；不過 Cayley–Hamilton 的證明實際用到的是第 48 章的 `mul_adj`，本章這些「行」的定理目前在函式庫中沒有被其他模組直接引用，主要是讓行列式理論完整。
