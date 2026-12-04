# 第 50 章　CayleyHamilton：每個方陣都是自己特徵多項式的根

> 原始檔：`Minilib/CayleyHamilton.lean`（約 176 行）　依賴：`Transpose`（第 49 章）、`PowerSeries`（第 40 章）　新增公理：無

## 本章重點

本章證明線性代數的經典定理——**Cayley–Hamilton 定理**（`cayley_hamilton`）：對任意交換環 `R` 上的方陣 `A`，令 `χ_A(t) = det(tI − A)` 為它的**特徵多項式**，則把矩陣 `A` 代進去會得到零矩陣：

$$\chi_A(A) = 0$$

證明方法是「伴隨矩陣 + 逐係數比較 + 伸縮和」：把第 48 章的 `(tI − A)·adj(tI − A) = χ_A(t)·I` 依 `t` 的次方逐項比較，得到一串遞迴關係，再一路加起來（伸縮相消）。為了讓「元素是多項式的矩陣」有行列式可算，本章把係數放在第 40 章的**形式冪級數環** `PS R` 裡。全章**零公理**，適用任意 `n` 與任意交換環。

## 數學背景

### 特徵多項式

對 `n×n` 矩陣 `A`，**特徵矩陣**是 `tI − A`——每個元素是 `t` 的多項式（對角線是 `t − Aᵢᵢ`，其他是 `−Aᵢⱼ`）。它的行列式

$$\chi_A(t) = \det(tI - A) = c_0 + c_1 t + \dots + c_n t^n$$

叫做**特徵多項式**（characteristic polynomial）。例如 `A = [[a, b], [c, d]]`，`χ_A(t) = (t−a)(t−d) − bc = t² − (a+d)t + (ad − bc)`。

**Cayley–Hamilton 定理**說：把多項式裡的 `t` 換成矩陣 `A`（常數項 `c₀` 換成 `c₀ I`），結果是零矩陣：`c₀ I + c₁ A + … + cₙ Aⁿ = 0`。2×2 情況就是 `A² − (a+d)A + (ad−bc)I = 0`（第 45 章已經有 `cayley_hamilton2`）。

> 常見的錯誤證明：「把 `t = A` 代入 `det(tI − A)`，得 `det(A − A) = det 0 = 0`」。這是錯的——`χ_A(A)` 是一個**矩陣**，而 `det(…)` 是一個**數**，型別根本對不上。

### 正確的證明（伴隨矩陣法）

1. 第 48 章給出：`(tI − A) · adj(tI − A) = χ_A(t) · I`。
2. `adj(tI − A)` 的每個元素是 `(n−1)×(n−1)` 子式的行列式，次數 `≤ n − 1`。把它按 `t` 的次方拆開：`adj(tI − A) = B₀ + B₁ t + … + B_{n−1} t^{n−1}`，每個 `Bₖ` 是**普通的常數矩陣**。
3. 比較等式兩邊 `tᵏ` 的係數。左邊 `(tI − A)(Σ Bⱼ tʲ)` 的 `tᵏ` 係數是 `B_{k−1} − A Bₖ`（約定 `B_{−1} = 0`），右邊是 `cₖ I`。所以

$$B_{k-1} = A B_k + c_k I \quad（對所有 k）$$

4. **伸縮和**（telescoping sum，相鄰項互相抵消的總和）：把上式兩邊左乘 `Aᵏ` 再對 `k = 0, 1, …, N` 加總：

$$\sum_{k\le N} c_k A^k = \sum_{k \le N}\left(A^k B_{k-1} - A^{k+1} B_k\right) = -A^{N+1} B_N$$

   也就是 `Σ_{k≤N} cₖ Aᵏ + A^{N+1} B_N = 0`。
5. 取 `N` 夠大使 `B_N = 0`（次數上界），就得到 `χ_A(A) = Σ cₖ Aᵏ = 0`。

### 為什麼用形式冪級數 `PS R`？

要算 `det(tI − A)`，元素必須住在一個**交換環**裡。第 39 章的 `Poly`（係數串列）沒有正規化（`[1, 0]` 與 `[1]` 是不同的串列），不是真正的環；而第 40 章的 `PS R := ℕ → R`（無窮係數序列）相等就是逐項相等，是道地的交換環（`PS.commRing`）。多項式就是「某一次以上係數全為 0」的冪級數，本章用 `DegLe f d`（「`f` 在 `d` 次以上係數都是 0」）來表達次數上界。

## 定義與符號

### 矩陣環

```lean
instance {n : Nat} : Zero (Mat n R) := ⟨fun _ _ => 0⟩
instance {n : Nat} : Neg (Mat n R) := ⟨fun A i j => -A i j⟩
instance {n : Nat} : One (Mat n R) := ⟨one⟩

/-- `(n + 1)×(n + 1)` 矩陣構成（非交換）環。 -/
instance matRing {n : Nat} : Ring (Mat (n + 1) R) where
  add_assoc _ _ _ := ext fun _ _ => Ring.add_assoc _ _ _
  add_comm := Matrix.add_comm
  -- …（省略）
  zero_ne_one h := by
    have := congrFun (congrFun h 0) 0
    exact Ring.zero_ne_one (this.trans (show (one : Mat (n + 1) R) 0 0 = 1 from ite_eq_left rfl))
```

- 前三行是 `instance`（實例），告訴 Lean 矩陣有零（全 0 矩陣）、負號（逐元素取負）、單位元（單位矩陣）。
- `matRing` 宣告方陣構成一個 `Ring`（第 3 章的「環」型別類別）。每個欄位都引用第 45 章已證的矩陣性質（結合律、分配律等）。
- 為什麼只對 `(n + 1)×(n + 1)`？本庫的 `Ring` 要求 `0 ≠ 1`（欄位 `zero_ne_one`）。`0×0` 矩陣只有一個（空矩陣），`0 = 1`，所以不是環。證明 `0 ≠ 1` 時看 `(0, 0)` 這個元素：零矩陣是 `0`、單位矩陣是 `1`，而 `R` 本身 `0 ≠ 1`。
- 有了 `matRing`，矩陣就能用通用的 `npow`（次方）、`+`、`*`，例如 `npow A k` 就是 `Aᵏ`。

### 環上的有限和

```lean
/-- 環上的有限和（`Binomial.sumRange` 需要交換環）。 -/
def rsum {M : Type} [Ring M] (f : Nat → M) : Nat → M
  | 0 => 0
  | N + 1 => rsum f N + f N
```

`rsum f N = f 0 + f 1 + … + f (N−1)`。第 6 章的 `sumRange` 要求交換環，但矩陣乘法不交換，所以另外寫一個只需 `Ring` 的版本。

### 特徵矩陣與特徵多項式

```lean
/-- 特徵矩陣 `tI − A`（係數在冪級數環 `PS R`）。 -/
def charMat {n : Nat} (A : Mat n R) : Mat n (PS R) :=
  fun i j => (if i = j then PS.T else 0) + -PS.C (A i j)

/-- **特徵多項式** `χ_A(t) = det(tI − A)`；`charPoly A k` 是 `tᵏ` 的係數。 -/
def charPoly {n : Nat} (A : Mat n R) : PS R := det n (charMat A)
```

- `PS.T` 是變數 `t`；`PS.C a` 是常數 `a`（第 40 章）。
- 第 `(i, j)` 元素：對角線 `t − Aᵢᵢ`、其他 `−Aᵢⱼ`。
- `charPoly A : PS R` 本身是一個係數序列，所以 `charPoly A k` 直接就是 `tᵏ` 的係數 `cₖ`。注意 `det` 是對任意交換環定義的（第 46 章），這裡用在 `PS R` 上。

### 伴隨矩陣的係數矩陣

```lean
/-- 伴隨矩陣 `adj(tI − A)` 的第 `k` 個係數矩陣 `B_k`。 -/
def adjCoeff {n : Nat} (A : Mat (n + 1) R) (k : Nat) : Mat (n + 1) R :=
  fun i j => adj (charMat A) i j k
```

`adj (charMat A)` 是元素在 `PS R` 的矩陣；取每個元素的第 `k` 個係數，就得到常數矩陣 `Bₖ`。

### 多項式在矩陣上取值

```lean
/-- 以 `c` 為係數的多項式在矩陣 `A` 的值 `Σ_{k<N} c_k Aᵏ`。 -/
def aeval {n : Nat} (c : Nat → R) (A : Mat (n + 1) R) (N : Nat) : Mat (n + 1) R :=
  rsum (fun k => smul (c k) (npow A k)) N
```

`aeval c A N = c₀ I + c₁ A + … + c_{N−1} A^{N−1}`。因為係數序列 `c` 是無窮的，要指定加到第幾項 `N`。

## 招牌定理精講

### 定理：`Matrix.telescope`

- **Lean 敘述**：

```lean
theorem telescope {M : Type} [Ring M] (A : M) (B Bp c : Nat → M) (h0 : Bp 0 = 0)
    (hs : ∀ k, Bp (k + 1) = B k) (h : ∀ k, Bp k = A * B k + c k) :
    ∀ N, rsum (fun k => npow A k * c k) (N + 1) + npow A (N + 1) * B N = 0
```

- **白話翻譯**：在任意（不必交換的）環 `M` 中，給定元素 `A` 與三個序列 `B`、`Bp`、`c`：
  - `Bp` 是「往右平移一格的 `B`」：`Bp 0 = 0`、`Bp (k+1) = B k`（也就是 `Bp k = B_{k−1}`）；
  - 遞迴關係 `Bp k = A · B k + c k`。

  則對每個 `N`：`Σ_{k ≤ N} Aᵏ cₖ + A^{N+1} B_N = 0`。這就是數學背景第 4 步的伸縮和，抽象成一般環上的引理。

- **證明思路**：對 `N` 歸納。
  - `N = 0`：`c₀ + A B₀ = Bp 0 = 0`。
  - `N → N+1`：新增的兩項是 `A^{N+1} c_{N+1} + A^{N+2} B_{N+1} = A^{N+1}(c_{N+1} + A B_{N+1}) = A^{N+1} Bp(N+1) = A^{N+1} B_N`，正好補回歸納假設中的最後一項。

- **Lean 證明逐段解說**：

```lean
  | 0 => by
    show 0 + One.one * c 0 + One.one * A * B 0 = 0
    rw [show (One.one : M) = 1 from rfl, Ring.one_mul, Ring.one_mul, Ring.zero_add, Ring.add_comm, ← h, h0]
```

基底：`show` 把目標按定義展開（`rsum` 一項、`npow A 0 = One.one`、`npow A 1 = One.one * A`）。接著化簡掉 `1·`、`0 +`，交換加法順序後就是 `A·B 0 + c 0`，用 `← h` 改寫成 `Bp 0`，再用 `h0` 得 `0`。

```lean
  | N + 1 => by
    have ih := telescope A B Bp c h0 hs h N
    show rsum _ (N + 1) + npow A (N + 1) * c (N + 1) + npow A (N + 1) * A * B (N + 1) = 0
    rw [Ring.mul_assoc, Ring.add_assoc, ← Ring.left_distrib, Ring.add_comm (c (N + 1)), ← h, hs]
    exact ih
```

歸納步驟：`ih` 是歸納假設。`show` 展開 `rsum` 的最後一項，以及 `npow A (N+2) = npow A (N+1) * A`。然後一串改寫把 `A^{N+1} c + A^{N+1} A B` 合成 `A^{N+1} (A B + c)`（左分配律倒過來用），再用 `← h` 換成 `A^{N+1} Bp(N+1)`，`hs` 換成 `A^{N+1} B_N`，目標就和 `ih` 一模一樣。注意整個過程**沒有用到乘法交換律**，因為矩陣乘法不交換。

### 定理：`Matrix.adjCoeff_rec`

- **Lean 敘述**：

```lean
theorem adjCoeff_rec {n : Nat} (A : Mat (n + 1) R) (k : Nat) :
    (if k = 0 then 0 else adjCoeff A (k - 1)) = A * adjCoeff A k + smul (charPoly A k) one := by
```

- **白話翻譯**：對每個 `k`，`B_{k−1} = A·Bₖ + cₖ I`，其中 `k = 0` 時左邊約定為零矩陣。這就是數學背景第 3 步「逐係數比較」。

- **證明思路**：取第 48 章 `mul_adj (charMat A)`——即 `(tI − A)·adj(tI − A) = χ·I`——的第 `(i, j)` 元素的 `tᵏ` 係數。左邊用 `(tI − A)ᵢₗ` 的形狀算出係數：`t·P` 的第 `k` 係數是 `P_{k−1}`，`−Aᵢₗ·P` 的第 `k` 係數是 `−Aᵢₗ Pₖ`。

- **Lean 證明逐段解說**：

先看關鍵的輔助定理：

```lean
theorem charMat_mul_apply {n : Nat} (A : Mat n R) (i l : Fin n) (P : PS R) (k : Nat) :
    (charMat A i l * P) k = (if i = l then (if k = 0 then 0 else P (k - 1)) else 0) + -(A i l * P k) := by
```

它說 `((tI − A)ᵢₗ · P)` 的 `tᵏ` 係數 = `[i = l]·P_{k−1} − Aᵢₗ Pₖ`。證明用分配律拆開，再用第 40 章的 `T_mul_apply`（乘 `t` 是平移）與 `C_mul_apply`（乘常數是逐項乘）。

主證明：

```lean
  apply ext; intro i j
  have h := congrFun (congrFun (congrFun (mul_adj (charMat A)) i) j) k
  rw [mul_apply, PS_sumFin_apply] at h
  simp only [charMat_mul_apply] at h
  rw [sumFin_add, sumFin_ite] at h
```

- `mul_adj (charMat A)` 是矩陣等式；連續三次 `congrFun` 分別代入 `i`、`j`、`k`，得到「第 `(i,j)` 元素的第 `k` 個係數」相等。
- `mul_apply` 展開矩陣乘法為 `Σₗ`；`PS_sumFin_apply` 把「和的第 `k` 係數」換成「第 `k` 係數的和」。
- `charMat_mul_apply` 把每一項算出來；`sumFin_add` 把和拆成兩個和，`sumFin_ite` 把「只有 `l = i` 那項非零」的和收成一項。

```lean
  have hr : (smul (det (n + 1) (charMat A)) one : Mat (n + 1) (PS R)) i j k
      = charPoly A k * (one : Mat (n + 1) R) i j := by
    -- …（省略：分 i = j 與 i ≠ j 兩種情況）
  rw [hr] at h
  have hA : sumFin (n + 1) (fun l => -(A i l * adj (charMat A) l j k)) = -(A * adjCoeff A k) i j := by
    rw [mul_apply, neg_sumFin]; rfl
  rw [hA] at h
```

`hr` 處理右邊：`χ·I` 的 `(i,j)` 元素的第 `k` 係數 = `cₖ·[i = j]`。`hA` 把左邊剩下的和辨認為 `−(A·Bₖ)ᵢⱼ`。

```lean
  show _ = (A * adjCoeff A k) i j + charPoly A k * (one : Mat (n + 1) R) i j
  by_cases hk : k = 0
  · rw [ite_eq_left hk] at h ⊢; show (0 : R) = _; grind
  · rw [ite_eq_right hk] at h ⊢; show adj (charMat A) i j (k - 1) = _; grind
```

最後分 `k = 0`（左邊是 0）與 `k > 0`（左邊是 `B_{k−1}` 的元素）兩種情況，`h` 已是一個環上的線性等式，交給 `grind` 移項。`at h ⊢` 表示同時改寫假設 `h` 與目標（`⊢`）。

### 定理：`Matrix.cayley_hamilton`

- **Lean 敘述**：

```lean
theorem cayley_hamilton {n : Nat} (A : Mat (n + 1) R) : aeval (charPoly A) A (n + 2) = 0 := by
```

- **白話翻譯**：`A` 是任意交換環上的 `(n+1)×(n+1)` 矩陣。把特徵多項式的係數 `c₀, …, c_{n+1}` 代入，`c₀ I + c₁ A + … + c_{n+1} A^{n+1} = 0`。因為特徵多項式次數 `≤ n+1`（`degLe_charPoly`），取前 `n+2` 項就是整個 `χ_A(A)`。

- **證明思路**：把 `telescope` 套在 `M = 矩陣環`、`B = adjCoeff A`、`Bp k = B_{k−1}`、`c k = cₖ I` 上，遞迴關係由 `adjCoeff_rec` 提供，取 `N = n + 1`。因為 `adj(tI − A)` 的次數 `≤ n`，`B_{n+1} = 0`（`adjCoeff_eq_zero`），伸縮和的尾項消失。

- **Lean 證明逐段解說**：

```lean
  have ht := telescope A (adjCoeff A) (fun k => if k = 0 then 0 else adjCoeff A (k - 1))
    (fun k => smul (charPoly A k) one) (ite_eq_left rfl)
    (fun k => by show (if k + 1 = 0 then _ else _) = _; rw [ite_eq_right (by omega)]; rfl)
    (adjCoeff_rec A) (n + 1)
```

逐一餵參數給 `telescope`：
- `Bp` 取 `fun k => if k = 0 then 0 else B (k−1)`；
- `h0 : Bp 0 = 0` 由 `ite_eq_left rfl`（條件 `0 = 0` 成立，取左邊）；
- `hs : Bp (k+1) = B k`：`k + 1 ≠ 0`，取右邊，`(k+1)−1 = k` 由 `rfl`；
- `h` 正是 `adjCoeff_rec A`；
- `N = n + 1`。

得到 `ht : rsum (fun k => Aᵏ · (cₖ I)) (n+2) + A^{n+2} · B_{n+1} = 0`。

```lean
  rw [adjCoeff_eq_zero A (by omega : n < n + 1), Ring.mul_zero, Ring.add_zero] at ht
  rw [show (fun k => npow A k * smul (charPoly A k) one) = fun k => smul (charPoly A k) (npow A k) from
    funext fun k => by rw [mul_smul]; congr 1; exact Matrix.mul_one _] at ht
  exact ht
```

- `adjCoeff_eq_zero`：`n < n+1`，所以 `B_{n+1} = 0`，尾項化成 `0`。
- 把 `Aᵏ · (cₖ I)` 改寫成 `cₖ · Aᵏ`（`mul_smul` 加上 `X · I = X`），這樣 `ht` 的左邊就恰好是 `aeval` 的定義。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `matRing` | `(n+1)×(n+1)` 矩陣構成（非交換）環 | 每個欄位引用第 45 章的矩陣性質；`0 ≠ 1` 看 `(0,0)` 元素 |
| `PS_sumFin_apply` | 冪級數「和的第 `k` 係數 = 第 `k` 係數的和」 | 對項數 `n` 歸納，`PS.add_apply` |
| `charMat_mul_apply` | `((tI − A)ᵢₗ · P)ₖ = [i = l] P_{k−1} − Aᵢₗ Pₖ` | 分配律 + `T_mul_apply`、`C_mul_apply` |
| `degLe_sumFin` | 每項次數 `≤ d` ⇒ 和的次數 `≤ d` | 對項數歸納，`DegLe.add` |
| `degLe_sign` | `(−1)ʲ`（在 `PS R` 中）次數 `≤ 0` | 對 `j` 歸納，`DegLe.mul` |
| `degLe_det` | 每個元素次數 `≤ 1` 的 `m×m` 矩陣，行列式次數 `≤ m` | 對 `m` 歸納，沿第 0 列展開：`(−1)ʲ`（≤0）×元素（≤1）×子式（≤m−1），用 `DegLe.mul` 與 `mono` |
| `degLe_charMat` | 特徵矩陣每個元素次數 `≤ 1` | `t`（≤1）加上常數（≤0） |
| `degLe_charPoly` | 特徵多項式次數 `≤ n` | `degLe_det` + `degLe_charMat` |
| `adjCoeff_eq_zero` | `k > n` 時 `Bₖ = 0` | `adj` 的元素是 `n×n` 子式的行列式乘上符號，次數 `≤ n` |

原始碼開頭也說明了刻意不做的部分：沒有證明 `χ` 的首項係數為 1、`c₀ = (−1)ⁿ det A`，也沒有談特徵值與特徵向量（下一章 `CharPoly` 補上一部分）。

## 本章值得注意的 Lean 寫法

- **`instance … where`**：替一個型別提供型別類別的實作，`where` 後面逐欄位填入證明。這裡讓 `Mat (n+1) R` 成為 `Ring`，之後就能使用所有為一般 `Ring` 證過的引理與記號（`npow`、`Ring.mul_assoc`…）。
- **抽象化引理**：`telescope` 寫在任意 `[Ring M]` 上，而不是只針對矩陣。這是常見的手法：把核心代數論證抽出來，讓它不被矩陣的細節干擾。
- **`congrFun` 連用**：`congrFun (congrFun (congrFun h i) j) k` 從「矩陣（三層函式）相等」一路取到單一係數相等。
- **`rw … at h ⊢`**：同時改寫假設 `h` 與目標。
- **`(by omega : n < n + 1)`**：當場用 `omega` 產生一個證明，並用型別註記說明它證的是什麼。
- **`refine PS.DegLe.add ?_ (…)`**（在 `degLe_charMat`）：`refine` 像 `exact`，但允許留下 `?_` 這種「洞」，之後再補。
- **`.mono (by omega)`**：點記法；`h.mono hde` 等同 `PS.DegLe.mono h hde`，把次數上界放寬。
- **`DegLe f d` 是函式型別的命題**：定義為 `∀ k, d < k → f k = 0`，所以在 `adjCoeff_eq_zero` 中可以直接寫 `this k (by omega)` 把它當函式套用。

## 小結

本章用「伴隨矩陣恆等式逐係數比較 + 抽象的伸縮和引理」證出了任意大小、任意交換環上的 Cayley–Hamilton 定理，並用形式冪級數環巧妙地繞過了「多項式串列不是環」的問題。下一章第 51 章（`CharPoly`）直接建立在本章的 `charPoly`、`charMat` 之上，進一步計算特徵多項式的係數；之後第 201 章（`Eigen`）會再用到它來討論特徵值。
