# 第 45 章　Matrix：矩陣代數與小維度行列式

> 原始檔：`Minilib/Matrix.lean`（約 376 行）　依賴：`Grind`（第 5 章）　新增公理：無

## 本章重點

本章是整個線性代數系列的起點：在任意交換環 `R` 上定義 **n×n 矩陣** `Mat n R`，以及對有限集合 `Fin n` 求和的 `sumFin`。結論可以分成三塊：

1. **有限和工具**：`sumFin` 的線性、**交換求和順序**（`sumFin_comm`）、**指示和**（`sumFin_ite`，「只有一項非零的和」）。
2. **矩陣代數定律**：乘法結合律 `mul_assoc`、分配律、`IA = AI = A`、`(AB)ᵀ = BᵀAᵀ`、跡（trace）的 `tr(AB) = tr(BA)`。
3. **小維度行列式**：2×2 與 3×3 的行列式公式、乘法性 `det(AB) = det A · det B`、2×2 伴隨矩陣公式 `A·adj(A) = det(A)·I`、2×2 反矩陣、2×2 Cayley–Hamilton、2×2 Cramer 法則，以及 3×3 行列式的多線性與交錯性。

一般 `n` 的行列式在下一章（`Det`）處理；本章的小維度版本是它的「試點」。

## 數學背景

### 矩陣就是「兩個索引的函式」

一個 `n×n` 矩陣有 `n` 列、`n` 行，第 `i` 列第 `j` 行的元素記為 `Aᵢⱼ`。在 Lean 裡，最自然的表示就是一個函式：給它列號 `i` 和行號 `j`，回傳元素。索引的型別是 `Fin n`。

**`Fin n`** 是 Lean core 的型別，代表「小於 `n` 的自然數」`{0, 1, …, n − 1}`。它的每個元素是一個自然數 `val` 再加上證明 `val < n`。因此 `Fin 0` 是空的，`Fin 2 = {0, 1}`。

### 矩陣乘法與結合律

`(AB)ᵢⱼ = Σₖ Aᵢₖ Bₖⱼ`。結合律 `(AB)C = A(BC)` 的紙筆證明：

`((AB)C)ᵢⱼ = Σₗ (Σₖ Aᵢₖ Bₖₗ) Cₗⱼ = Σₗ Σₖ Aᵢₖ Bₖₗ Cₗⱼ`
`(A(BC))ᵢⱼ = Σₖ Aᵢₖ (Σₗ Bₖₗ Cₗⱼ) = Σₖ Σₗ Aᵢₖ Bₖₗ Cₗⱼ`

兩邊只差在求和順序，所以關鍵工具是「交換求和順序」。

### 單位矩陣與指示和

單位矩陣 `I` 的元素是 `Iᵢⱼ = [i = j]`（`i = j` 時 1，否則 0）。證明 `IA = A` 時：`(IA)ᵢⱼ = Σₖ [i = k] Aₖⱼ`，和裡只有 `k = i` 那一項非零，所以等於 `Aᵢⱼ`。這種「只剩一項」的和叫**指示和**。

### 跡

**跡**（trace）是對角線元素和 `tr(A) = Σᵢ Aᵢᵢ`。`tr(AB) = Σᵢ Σₖ Aᵢₖ Bₖᵢ`，`tr(BA) = Σₖ Σᵢ Bₖᵢ Aᵢₖ`，交換求和順序再用乘法交換律就相等。

### 小維度行列式

- 2×2：`det [[a, b], [c, d]] = ad − bc`。
- 3×3：Sarrus 公式（按第一列展開）。
- **伴隨矩陣**（adjugate）2×2：`adj [[a, b], [c, d]] = [[d, −b], [−c, a]]`，滿足 `A·adj(A) = det(A)·I`。若 `det A` 可逆（在**域**——每個非零元素都有乘法反元素的交換環——裡且 `det A ≠ 0`），就得到反矩陣 `A⁻¹ = (det A)⁻¹·adj(A)`。
- **Cayley–Hamilton**（2×2 版）：`A² − tr(A)·A + det(A)·I = 0`，也就是矩陣代入自己的特徵多項式會得 0。一般版本在第 50 章。

這些小維度的等式，本章大多是「把所有元素展開成多項式，交給 `grind` 驗證」。

## 定義與符號

### 對 `Fin n` 的有限和

```lean
/-- `Σ_{i : Fin n} f i`。 -/
def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)
```

對 `n` 遞迴：

- `n = 0`：空和是 0。
- `n + 1`：前 `n` 項的和加上最後一項。`Fin.castSucc : Fin n → Fin (n + 1)` 是把 `{0, …, n−1}` 看成 `{0, …, n}` 的子集（值不變）；`Fin.last n` 是 `Fin (n + 1)` 裡最大的元素 `n`。

### 矩陣與運算

```lean
/-- `n×n` 矩陣：`A i j` 是第 `i` 列第 `j` 行。 -/
def Mat (n : Nat) (R : Type) := Fin n → Fin n → R

/-- 加法。 -/
def add (A B : Mat n R) : Mat n R := fun i j => A i j + B i j

/-- 乘法：`(AB)ᵢⱼ = Σₖ Aᵢₖ Bₖⱼ`。 -/
def mul (A B : Mat n R) : Mat n R := fun i j => sumFin n (fun k => A i k * B k j)

/-- 單位矩陣。 -/
def one : Mat n R := fun i j => if i = j then 1 else 0

/-- 純量倍。 -/
def smul (c : R) (A : Mat n R) : Mat n R := fun i j => c * A i j

/-- 轉置。 -/
def transpose (A : Mat n R) : Mat n R := fun i j => A j i

instance : Add (Mat n R) := ⟨add⟩
instance : Mul (Mat n R) := ⟨mul⟩
```

- `Mat n R`：`Fin n → Fin n → R`，先給列號再給行號。
- `add`、`smul`、`transpose` 都是逐元素定義。
- `mul` 用 `sumFin`。
- `one` 是單位矩陣；注意本章**沒有**把它註冊成 `One` 實例，所以寫成 `one` 而不是 `1`。
- 只有 `+` 和 `*` 註冊成實例，因此可以寫 `A + B`、`A * B`。

另有跡：

```lean
/-- 跡：對角線元素和。 -/
def trace (A : Mat n R) : R := sumFin n (fun i => A i i)
```

### 小維度行列式

```lean
/-- 2×2 行列式 `ad − bc`。 -/
def det2 (A : Mat 2 R) : R := A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- 2×2 伴隨矩陣 `[[d, −b], [−c, a]]`。 -/
def adj2 (A : Mat 2 R) : Mat 2 R := fun i j =>
  if i = 0 then (if j = 0 then A 1 1 else -A 0 1) else (if j = 0 then -A 1 0 else A 0 0)

/-- 3×3 行列式（Sarrus 公式）。 -/
def det3 (A : Mat 3 R) : R :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)
    - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)
    + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)
```

這裡的減法 `a - b` 是第 3 章（`Algebra`）為環定義的 `a + -b`。

為了研究 3×3 行列式的結構，又定義了以三個「列向量」為參數的版本，以及列向量的線性組合：

```lean
/-- 以三個列向量 `u, v, w` 表示的 3×3 行列式（`det3 A = detRows (A 0) (A 1) (A 2)`）。 -/
def detRows (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- 三個列向量的線性組合 `a·x + b·y + c·z`。 -/
def lc3 (a b c : R) (x y z : Fin 3 → R) : Fin 3 → R := fun j => a * x j + b * y j + c * z j
```

`A 0` 是矩陣 `A` 的第 0 列（一個 `Fin 3 → R` 的函式），這是「矩陣 = 函式」表示法的方便之處。

## 招牌定理精講

### 定理：`Matrix.mul_assoc`

- **Lean 敘述**：

```lean
/-- **乘法結合律** `(AB)C = A(BC)`（關鍵是交換求和順序）。 -/
theorem mul_assoc (A B C : Mat n R) : A * B * C = A * (B * C) := by
```

- **白話翻譯**：對任意三個 `n×n` 矩陣 `A`、`B`、`C`（元素在交換環 `R` 裡），`(AB)C = A(BC)`。
- **證明思路**：比對第 `(i, j)` 個元素。左邊展開成 `Σₗ Σₖ Aᵢₖ Bₖₗ Cₗⱼ`，交換求和順序成 `Σₖ Σₗ …`，再收回成 `Σₖ Aᵢₖ (BC)ₖⱼ`。
- **Lean 證明逐段解說**：

```lean
  apply ext; intro i j
  rw [mul_apply, mul_apply]
```

`ext` 是本章的外延性定理：兩個矩陣所有元素相等就相等。`mul_apply` 把 `(X * Y) i j` 展開成 `sumFin n (fun k => X i k * Y k j)`。這裡只展開了最外層的乘法，內層的 `A * B`、`B * C` 留在和式裡。

```lean
  calc sumFin n (fun l => (A * B) i l * C l j)
      = sumFin n (fun l => sumFin n (fun k => A i k * B k l * C l j)) := by
        apply sumFin_congr; intro l; rw [mul_apply, sumFin_mul]
    _ = sumFin n (fun k => sumFin n (fun l => A i k * B k l * C l j)) := sumFin_comm _ _ _
    _ = sumFin n (fun k => A i k * (B * C) k j) := by
        apply sumFin_congr; intro k; rw [mul_apply, mul_sumFin]
        apply sumFin_congr; intro l; exact Ring.mul_assoc _ _ _
```

`calc` 是「一連串等式」的寫法，每一行 `_ = …` 的 `_` 代表上一行的右邊，後面 `:=` 給出這一步的理由。三步分別是：

1. 逐項（`sumFin_congr`）把 `(AB)ᵢₗ` 展開，並把 `· Cₗⱼ` 分配進內層和（`sumFin_mul`：`(Σ f)·c = Σ (f·c)`）。
2. 交換求和順序（`sumFin_comm`）。
3. 逐項把 `Aᵢₖ` 提出內層和（`mul_sumFin` 由右往左看），並用乘法結合律 `(Aᵢₖ Bₖₗ) Cₗⱼ = Aᵢₖ (Bₖₗ Cₗⱼ)` 對齊，就得到 `Aᵢₖ · (BC)ₖⱼ`。

`calc` 最後一行的右邊 `sumFin n (fun k => A i k * (B * C) k j)` 正是 `(A * (B * C)) i j` 展開後的樣子，所以整個目標成立。

### 定理：`Matrix.sumFin_ite`

- **Lean 敘述**：

```lean
/-- **指示和**：`Σ_k (if i = k then x k else 0) = x i`。 -/
theorem sumFin_ite (n : Nat) (i : Fin n) (x : Fin n → R) :
    sumFin n (fun k => if i = k then x k else 0) = x i := by
```

- **白話翻譯**：`i` 是某個固定索引，`x` 是任意的一列數。把所有 `k` 的「`k = i` 時取 `x k`，否則取 0」加起來，結果就是 `x i`。這是證明 `IA = A`、`AI = A` 的核心。
- **證明思路**：對 `n` 歸納。`n + 1` 時，`i` 要嘛是最後一個元素 `last n`，要嘛是某個 `castSucc i'`：
  - 若 `i = last n`：前 `n` 項的條件全不成立（`last n` 不等於任何 `castSucc k`），和為 0；最後一項是 `x (last n)`。
  - 若 `i = castSucc i'`：最後一項條件不成立，是 0；前 `n` 項由歸納假設等於 `x i`。
- **Lean 證明逐段解說**：

```lean
  induction n with
  | zero => exact i.elim0
```

`n = 0` 時 `i : Fin 0` 根本不存在；`Fin.elim0` 從「空型別的元素」推出任何東西。

```lean
  | succ n ih =>
    show sumFin n (fun k => if i = k.castSucc then x k.castSucc else 0)
      + (if i = Fin.last n then x (Fin.last n) else 0) = x i
    have hl : ∀ k : Fin n, Fin.last n ≠ k.castSucc := fun k h =>
      absurd (h ▸ Fin.castSucc_lt_last k) (Fin.lt_irrefl _)
```

- `show` 把 `sumFin (n+1)` 依定義展開成「前 `n` 項 + 最後一項」。
- `hl`：`last n` 不等於任何 `castSucc k`。證法：core 定理 `Fin.castSucc_lt_last k` 說 `castSucc k < last n`；如果假設 `h : last n = castSucc k`，用 `h ▸` 把它改寫成 `last n < last n`，跟 `Fin.lt_irrefl`（沒有元素小於自己）矛盾。`▸` 是「用等式改寫某個證明的型別」的符號。

```lean
    induction i using Fin.lastCases with
    | last => simp only [hl, ite_false, ite_true, sumFin_zero]; grind
    | cast i => simp only [Fin.castSucc_inj, (hl i).symm, ite_false, ih]; grind
```

- `induction i using Fin.lastCases`：用 core 的 `Fin.lastCases` 原理，把 `i : Fin (n+1)` 分成「`i = last n`」與「`i = castSucc i`」兩種情況。
- `last` 分支：`simp only [hl, ite_false, …]` 讓前 `n` 項的 `if` 全變成 0，`sumFin_zero` 把和變 0，最後一項 `if last = last` 變成 `x (last n)`；剩下 `0 + x = x` 給 `grind`。
- `cast` 分支：`Fin.castSucc_inj` 說 `castSucc i = castSucc k ↔ i = k`，於是前 `n` 項正好是歸納假設 `ih` 的形狀；`(hl i).symm` 讓最後一項的 `if` 變 0。剩下 `x i + 0 = x i`。
- 小提醒：`i`、`x` 在 `theorem` 的參數裡依賴 `n`，`induction n` 會自動把它們一起推廣，所以 `ih` 對任意 `i`、`x` 都能用。

### 定理：`Matrix.mul_adj2`

- **Lean 敘述**：

```lean
/-- **伴隨矩陣公式**：`A · adj(A) = det(A) · I`。 -/
theorem mul_adj2 (A : Mat 2 R) : A * adj2 A = smul (det2 A) one := by
```

- **白話翻譯**：對任意 2×2 矩陣 `A`，`A` 乘上它的伴隨矩陣，等於 `det(A)` 倍的單位矩陣。用元素寫就是
  `[[a, b], [c, d]] · [[d, −b], [−c, a]] = [[ad − bc, 0], [0, ad − bc]]`。
- **證明思路**：2×2 只有四個元素，逐一驗證即可：對角線是 `ad − bc`，非對角線 `a(−b) + ba = 0`、`cd + d(−c) = 0`。
- **Lean 證明逐段解說**：

```lean
  apply ext; intro i j
  rw [mul_apply, sumFin_two]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [adj2, det2, smul, one] <;> grind
```

1. `apply ext; intro i j`：逐元素比較。
2. `rw [mul_apply, sumFin_two]`：把乘法展開，`sumFin_two` 把對 `Fin 2` 的和寫成明確的兩項 `f 0 + f 1`。
3. `rcases fin2_cases i with rfl | rfl`：`fin2_cases` 說 `i = 0 ∨ i = 1`；`rfl` 樣式直接把 `i` 代換成 `0` 或 `1`。`<;>` 讓後面的指令對每個分支都執行，所以 `i`、`j` 兩次分情況共產生 4 個子目標。
4. `simp [adj2, det2, smul, one]` 展開定義並化簡 `if`（例如 `if (0 : Fin 2) = 0`），`grind` 驗證剩下的環恆等式。

有了 `mul_adj2`，在域上就能推出 2×2 反矩陣（`mul_inv2`），見下方表格。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `sumFin_add` | `Σ (f + g) = Σ f + Σ g` | 對 `n` 歸納，`grind` 重排 |
| `mul_sumFin`、`sumFin_mul` | `c·Σ f = Σ c·f`、`(Σ f)·c = Σ f·c` | 歸納 + 分配律；後者用交換律化成前者 |
| `sumFin_congr` | 逐項相等 ⇒ 和相等 | `funext` 後改寫 |
| `sumFin_zero` | `Σ 0 = 0` | 歸納 |
| `sumFin_comm` | 交換兩層 `sumFin` 的順序 | 對外層 `m` 歸納，用 `sumFin_add` |
| `ext` | 所有元素相等 ⇒ 矩陣相等 | 兩次 `funext` |
| `add_apply`、`mul_apply` | 加法、乘法的元素公式 | `rfl` |
| `mul_add`、`add_mul` | 左、右分配律 | 逐元素用 `sumFin_add` 與環分配律 |
| `add_comm` | `A + B = B + A` | 逐元素用環的加法交換律 |
| `one_mul`、`mul_one` | `IA = A`、`AI = A` | 把被加項改寫成指示形式後用 `sumFin_ite` |
| `transpose_transpose` | `(Aᵀ)ᵀ = A` | `rfl` |
| `transpose_mul` | `(AB)ᵀ = BᵀAᵀ` | 逐項乘法交換律 |
| `smul_mul`、`mul_smul` | `(cA)B = c(AB)`、`A(cB) = c(AB)` | `mul_sumFin` 後逐項整理 |
| `smul_smul`、`one_smul` | `c(dA) = (cd)A`、`1·A = A` | 逐元素環公理 |
| `trace_add`、`trace_smul`、`trace_transpose` | 跡是線性的、`tr(Aᵀ) = tr A` | 直接由 `sumFin_add`、`mul_sumFin`；轉置的對角線不變（`rfl`） |
| `trace_mul_comm` | `tr(AB) = tr(BA)` | `sumFin_comm` 加逐項乘法交換律 |
| `sumFin_two`、`sumFin_three` | 對 `Fin 2`、`Fin 3` 的和寫成明確的 2、3 項 | 展開定義，`zero_add` |
| `fin2_cases` | `Fin 2` 的元素只有 0 或 1 | 對 `⟨val, _⟩` 做 `match` |
| `det2_mul` | 2×2：`det(AB) = det A · det B` | 展開後 `grind` |
| `det2_one` | `det I = 1` | `simp` 後 `grind` |
| `cayley_hamilton2` | 2×2：`A² + det(A)·I = tr(A)·A` | 四個元素分情況，`simp [det2]` 後 `grind` |
| `det3_transpose`、`det2_transpose` | `det Aᵀ = det A`（3×3、2×2） | 展開後 `grind` |
| `det3_eq_detRows` | `det3 A = detRows (A 0) (A 1) (A 2)` | `rfl` |
| `detRows_lc_left`、`detRows_lc_mid`、`detRows_lc_right` | **多線性**：某一列是線性組合時，行列式也是對應的線性組合 | 展開後 `grind` |
| `detRows_self_left`、`detRows_self_right`、`detRows_self_outer` | **交錯性**：兩列相同（第 1、2 列；2、3 列；1、3 列）⇒ 行列式為 0 | 展開後 `grind` |
| `detRows_swap_left`、`detRows_swap_right` | 交換相鄰兩列，行列式變號 | 展開後 `grind` |
| `mul_row` | `AB` 的第 `i` 列 = `B` 各列以 `Aᵢ₀, Aᵢ₁, Aᵢ₂` 為係數的線性組合 | `funext` 後 `sumFin_three` |
| `det3_mul` | 3×3：`det(AB) = det A · det B` | 全部展開（原始碼註解說約 288 項）交給 `grind` |
| `mul_inv2` | 域上、`det A ≠ 0` ⇒ `A · ((det A)⁻¹·adj A) = I` | `mul_smul`、`mul_adj2`、`smul_smul` 再用 `Field.mul_inv_cancel` |
| `cramer2` | 2×2 Cramer 法則：`D = ad − bc ≠ 0` 時，`x = (ed − bf)/D`、`y = (af − ec)/D` 是 `ax + by = e`、`cx + dy = f` 的解 | 先用 `grind` 證兩個無除法恆等式，再消掉 `D·D⁻¹` |
| `cramer2_unique` | 任何解都滿足 `x·D = ed − bf`、`y·D = af − ec`（解唯一） | `subst` 代入方程後 `grind` |

關於 `det3_mul`：原始碼註解說明，早期版本因為自動化 tactic 逾時，改走「多線性展開成 27 項、其中兩列相同的 21 項為 0」的結構化證明，所以才有 `detRows`、`lc3` 這套引理；現在改用 `grind` 直接展開，這些引理保留下來，作為下一章一般 `n` 行列式理論的雛形。

## 本章值得注意的 Lean 寫法

- **`Fin n`、`Fin.castSucc`、`Fin.last`、`Fin.lastCases`**：Lean core 對有限索引的工具。`sumFin` 依「前 `n` 個 + 最後一個」遞迴，所以證明時也常用 `Fin.lastCases` 把索引分成「最後一個」與「前面的」。
- **`calc`**：串連多步等式，每一步單獨給理由，閱讀起來就像紙筆證明。
- **`h ▸ e`**：用等式 `h` 改寫證明 `e` 的型別。
- **`i.elim0`**：`Fin 0` 沒有元素，拿到一個就可以推出任何結論。
- **`rcases … with rfl | rfl <;> … <;> …`**：分情況並直接代入；`<;>` 把後續指令套用到每個分支，四行就處理完 2×2 的四個元素。
- **`simp only [...]; grind` 的組合**：小維度恆等式的標準做法——先用 `simp only` 把定義展開成純粹的環運算式，再讓 `grind`（本庫透過第 5 章 `Grind` 橋接的自動化 tactic）驗證多項式恆等式。
- **`omit [CommRing R] in`**：`ext`、`transpose_transpose` 用不到環結構，用這個寫法讓它們不帶多餘的型別類別參數。
- **`congr 1; funext i`**（`sumFin_mul`）：`congr 1` 把 `sumFin n f = sumFin n g` 化成 `f = g`，再用 `funext` 逐點證明。
- **`{F : Type} [Field F]`**：`mul_inv2`、`cramer2` 需要除法，所以額外要求係數在域裡；`Field.inv` 是乘法反元素，`Field.mul_inv_cancel` 說 `a ≠ 0 → a * inv a = 1`。
- **`refine ⟨?_, ?_⟩`**（`cramer2`）：結論是「且」，`refine` 留下兩個待證的洞 `?_`，分別處理。
- **`subst h1 h2`**（`cramer2_unique`）：`h1 : a * x + b * y = e` 的右邊是變數 `e`，`subst` 會把 `e` 全部換成左邊的式子。

## 小結

本章用「矩陣 = 兩個索引的函式」建立了 `n×n` 矩陣的基本代數，關鍵工具是 `sumFin` 的交換求和順序與指示和；小維度行列式的公式則多半直接展開交給 `grind`。下一章第 46 章（`Det`）以本章為基礎，用 Leibniz 展開／餘因子展開定義一般 `n` 的行列式，並把本章 3×3 的多線性、交錯性推廣到任意維度；第 150 章（`Geometry`）也匯入本模組。
