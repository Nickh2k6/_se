# 第 98 章　Hilbert：Hilbert 空間與閉凸集的最近點

> 原始檔：`Minilib/Hilbert.lean`（約 162 行）　依賴：`OpenMapping`（第 97 章）　新增公理：無（本層零公理；會用到第 12 章 `Real` 原有的實數完備性公理 `completeness` 與「`V` 完備」這個前提）

## 本章重點

這一章把前面的「賦範空間」升級成「**Hilbert 空間**」——有內積（可以談角度、垂直）的完備空間——並證明 Hilbert 空間幾何最重要的定理之一：

> **閉凸集的最近點定理**：在完備內積空間中，若 `K` 是非空、（中點）凸、閉的集合，則對每個點 `x`，`K` 裡都有一點 `y` 離 `x` 最近：`‖x − y‖ ≤ ‖x − z‖` 對所有 `z ∈ K`。

招牌定理是 `closest_point`，它的核心工具是 `parallelogram`（平行四邊形律）。這個定理是下一章第 99 章 `Riesz`（Riesz 表示定理）的基礎：正交投影、正交補分解都從「最近點」而來。

## 數學背景

### 內積與 Hilbert 空間

- **內積**（inner product）`⟨u, v⟩`：把兩個向量變成一個實數的運算，推廣了 `ℝⁿ` 中的點積 `u·v = u₁v₁ + … + uₙvₙ`。要求對稱（`⟨u, v⟩ = ⟨v, u⟩`）、線性、`⟨u, u⟩ = ‖u‖²`。
- **Hilbert 空間**：有內積、且（由內積導出的範數下）完備的空間。`ℝⁿ` 是最簡單的例子；無限維的例子如「平方可和數列」空間 `ℓ²`。
- 本庫第 89 章 `InnerProduct` 已經有一個獨立的內積空間類別 `InnerVS`；本章另外定義 `HilbertVS`，它**建立在 `NormedVS` 之上**，好讓前幾章的完備性、Baire、開映射等工具可以直接沿用。

### 平行四邊形律

`‖a + b‖² + ‖a − b‖² = 2‖a‖² + 2‖b‖²`。幾何意義：平行四邊形兩條對角線的平方和，等於四條邊的平方和。展開內積就能證：

`⟨a+b, a+b⟩ + ⟨a−b, a−b⟩ = (⟨a,a⟩ + 2⟨a,b⟩ + ⟨b,b⟩) + (⟨a,a⟩ − 2⟨a,b⟩ + ⟨b,b⟩)`。

這條恆等式是「內積空間」的招牌——一般賦範空間不一定滿足。

### 凸集與最近點

- **凸集**（convex set）：集合中任兩點連線上的點都還在集合裡。本庫使用較弱的「**中點凸**」：任兩點 `u, v ∈ K` 的中點 `(u+v)/2` 也在 `K` 裡（寫成「存在 `m ∈ K` 使 `2m = u + v`」）。
- **距離** `d = dist(x, K) = inf { ‖x − z‖ : z ∈ K }`：`x` 到 `K` 中各點距離的最大下界（下確界，infimum）。
- 最近點定理說這個下確界**真的被某點達到**。在不完備或非凸的情形可能失敗（例如在 `ℝ²` 中把一個開圓盤當 `K`，圓外的點就找不到最近點，因為 `K` 不閉）。

### 紙筆證明

1. 取極小化序列 `yₙ ∈ K`，`‖x − yₙ‖ < d + 1/(n+1)`。
2. 對 `a = x − yₙ`、`b = x − yₘ` 用平行四邊形律：
   `‖yₙ − yₘ‖² = 2‖x − yₙ‖² + 2‖x − yₘ‖² − ‖2x − yₙ − yₘ‖²`。
   因為中點 `mid = (yₙ + yₘ)/2 ∈ K`，`‖2x − yₙ − yₘ‖ = 2‖x − mid‖ ≥ 2d`，所以
   `‖yₙ − yₘ‖² ≤ 2(d + eₙ)² + 2(d + eₘ)² − 4d²`（`eₙ = 1/(n+1)`），當 `n, m` 大時趨近 0。
3. 所以 `(yₙ)` 是 Cauchy 數列；空間完備，收斂到 `y`；`K` 閉，`y ∈ K`。
4. `‖x − y‖ = lim ‖x − yₙ‖ = d`，因此 `y` 就是最近點。

## 定義與符號

### `HilbertVS`：內積空間類別

```lean
/-- **內積空間**（以賦範空間為底）。 -/
class HilbertVS (V : Type) extends NormedVS V where
  inner : V → V → Real
  inner_comm : ∀ u v, inner u v = inner v u
  inner_add_left : ∀ u v w, inner (add u v) w = inner u w + inner v w
  inner_smul_left : ∀ (c : Real) u v, inner (smul c u) v = c * inner u v
  inner_self : ∀ u, inner u u = norm u * norm u
```

- `extends NormedVS V`：「繼承」賦範空間的所有欄位（加法、純量乘法、範數及其公理），再加上下面的新欄位。
- `inner`：內積運算 `⟨u, v⟩`。
- `inner_comm`：對稱性。
- `inner_add_left`、`inner_smul_left`：對第一個變數線性（加法、純量乘法）。
- `inner_self`：`⟨u, u⟩ = ‖u‖·‖u‖`，把內積和已有的範數綁在一起。

注意這裡沒有把「完備」放進類別；需要時以前提 `Complete V` 另外加。

### 兩個 `ac_rfl` 用的實例

```lean
instance hAssoc : Std.Associative (NormedVS.add : V → V → V) := ⟨NormedVS.add_assoc⟩
instance hComm : Std.Commutative (NormedVS.add : V → V → V) := ⟨NormedVS.add_comm⟩
```

和第 97 章 `addAssoc'`、`addComm'` 相同用途：讓 `ac_rfl` 能處理加法的重排。

## 招牌定理精講

### 定理：`Minilib.Functional.HilbertVS.parallelogram`

- **Lean 敘述**：

```lean
theorem parallelogram (a b : V) :
    norm (add a b) * norm (add a b) + norm (sub a b) * norm (sub a b) = (1 + 1) * (norm a * norm a) + (1 + 1) * (norm b * norm b) := by
```

- **白話翻譯**：對任意兩向量 `a`、`b`，`‖a + b‖² + ‖a − b‖² = 2‖a‖² + 2‖b‖²`。
- **證明思路**：把四個「範數平方」全部換成內積，用線性展開，`⟨a, b⟩` 項正負抵銷。
- **Lean 證明逐段解說**：

```lean
  rw [← inner_self, ← inner_self, ← inner_self, ← inner_self, inner_add_left, inner_add_right, inner_add_right,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_comm b a]
  grind
```

- `← inner_self`（反向改寫）把 `norm u * norm u` 換回 `inner u u`，四次對應四個平方項（兩邊共 4 處）。
- 接著用 `inner_add_left/right`、`inner_sub_left/right` 展開 `⟨a+b, a+b⟩` 與 `⟨a−b, a−b⟩`。
- `inner_comm b a` 把 `⟨b, a⟩` 統一成 `⟨a, b⟩`。
- 剩下的是實數多項式恆等式，交給 `grind`。

`inner_add_right`、`inner_sub_right` 等右側版本是本章先用 `inner_comm` 從左側版本推出的輔助定理。

### 定理：`Minilib.Functional.closest_point`

- **Lean 敘述**：

```lean
theorem closest_point (hC : Complete V) {K : V → Prop} (hne : ∃ y, K y)
    (hmid : ∀ u v, K u → K v → ∃ m, K m ∧ smul (1 + 1) m = add u v) (hcl : SeqClosed K) (x : V) :
    ∃ y, K y ∧ ∀ z, K z → norm (sub x y) ≤ norm (sub x z) := by
```

- **白話翻譯**：
  - `hC`：`V` 完備（所以是 Hilbert 空間）。
  - `K`：一個子集合；`hne`：`K` 非空。
  - `hmid`：中點凸——`K` 中任兩點 `u, v` 的中點 `m`（`2m = u + v`）也在 `K` 中。
  - `hcl`：`K` 是（序列）閉集。
  - `x`：任意一點。
  - 結論：存在 `y ∈ K`，對所有 `z ∈ K` 都有 `‖x − y‖ ≤ ‖x − z‖`。

- **證明思路**：見「數學背景」四步。

- **Lean 證明逐段解說**：

**(1) 構造下確界 `d`。** 本庫的實數完備性公理 `completeness` 只提供「上確界」（supremum，最小上界），所以先對集合 `{−‖x − z‖ : z ∈ K}` 取上確界 `L`，再令 `d = −L`。

```lean
  obtain ⟨y0, hy0⟩ := hne
  have hS : ∃ L, (∀ t ∈ (fun t => ∃ z, K z ∧ t = -norm (sub x z)), t ≤ L) ∧
      (∀ b, (∀ t ∈ (fun t => ∃ z, K z ∧ t = -norm (sub x z)), t ≤ b) → L ≤ b) :=
    completeness _ ⟨_, y0, hy0, rfl⟩ ⟨0, fun t ⟨z, _, hz⟩ => by have := norm_nonneg (sub x z); grind⟩
  obtain ⟨L, hL1, hL2⟩ := hS
  have hd_le : ∀ z, K z → -L ≤ norm (sub x z) := fun z hz => by have := hL1 _ ⟨z, hz, rfl⟩; grind
  have hd0 : 0 ≤ -L := by have := hL2 0 (fun t ⟨z, _, hz⟩ => by have := norm_nonneg (sub x z); grind); grind
  have happ : ∀ ε, 0 < ε → ∃ z, K z ∧ norm (sub x z) < -L + ε := fun ε hε => by
    obtain ⟨t, ⟨z, hz, ht⟩, hlt⟩ := exists_lt_of_sup (s := fun t => ∃ z, K z ∧ t = -norm (sub x z)) hε ⟨_, y0, hy0, rfl⟩
      ⟨0, fun t ⟨z, _, hz⟩ => by have := norm_nonneg (sub x z); grind⟩ ⟨hL1, hL2⟩
    exact ⟨z, hz, by grind⟩
  obtain ⟨d, hd⟩ : ∃ d, d = -L := ⟨_, rfl⟩
  rw [← hd] at hd_le hd0 happ
```

- 集合在 Lean 裡寫成 `fun t => ∃ z, K z ∧ t = -norm (sub x z)`（「`t` 是某個 `−‖x − z‖`」）。非空靠 `y0`，有上界 0（因為範數非負）。
- `hd_le`：`d` 是下界（`d ≤ ‖x − z‖`）。`hd0`：`d ≥ 0`。
- `happ`：`d` 是**最大**下界——任給 `ε`，有 `z ∈ K` 使 `‖x − z‖ < d + ε`（`exists_lt_of_sup` 是第 12 章「上確界附近一定有集合的點」）。

**(2) 極小化序列 `y`。**

```lean
  obtain ⟨y, hy⟩ : ∃ y : Nat → V, ∀ n, K (y n) ∧ norm (sub x (y n)) < d + inv (natCast n + 1) :=
    ⟨fun n => Classical.choose (happ _ (inv_succ_pos n)), fun n => Classical.choose_spec (happ _ (inv_succ_pos n))⟩
```

對每個 `n` 用 `happ` 取 `ε = 1/(n+1)`，`Classical.choose` 把它們串成序列。

**(3) 主要估計 `key`（平行四邊形律）。**

```lean
  have key : ∀ n m, norm (sub (y n) (y m)) * norm (sub (y n) (y m))
      ≤ (1 + 1) * ((d + inv (natCast n + 1)) * (d + inv (natCast n + 1)))
        + (1 + 1) * ((d + inv (natCast m + 1)) * (d + inv (natCast m + 1))) - (1 + 1 + 1 + 1) * (d * d) := fun n m => by
    obtain ⟨mid, hmK, hmid'⟩ := hmid (y n) (y m) (hy n).1 (hy m).1
    have par := HilbertVS.parallelogram (sub x (y n)) (sub x (y m))
    rw [add_sub_sub, norm_sub_sub_swap, ← two_smul' x, ← hmid', smul_sub', norm_two_smul] at par
    have h1 := hd_le mid hmK
    have h2 := sq_le_sq' hd0 h1
    have h3 := sq_le_sq' (norm_nonneg _) (le_of_lt (hy n).2)
    have h4 := sq_le_sq' (norm_nonneg _) (le_of_lt (hy m).2)
    grind
```

- 取 `yₙ`、`yₘ` 的中點 `mid ∈ K`。
- 對 `a = x − yₙ`、`b = x − yₘ` 用平行四邊形律得 `par`。
- 一連串 `rw` 改寫 `par`：
  - `add_sub_sub`：`(x − yₙ) + (x − yₘ) = (x + x) − (yₙ + yₘ)`；
  - `norm_sub_sub_swap`：`‖(x − yₙ) − (x − yₘ)‖ = ‖yₙ − yₘ‖`；
  - `← two_smul' x`、`← hmid'`：`x + x = 2x`、`yₙ + yₘ = 2·mid`；
  - `smul_sub'`、`norm_two_smul`：`‖2x − 2mid‖ = 2‖x − mid‖`。
- `h2`：`d² ≤ ‖x − mid‖²`；`h3`、`h4`：`‖x − yₙ‖² ≤ (d + eₙ)²` 等（`sq_le_sq'`：`0 ≤ a ≤ b ⇒ a² ≤ b²`）。
- `grind` 把它們線性組合得出 `key`。

**(4) Cauchy。** 給 `ε`，取 `N` 使 `eₙ < min(1, ε²/(8d + 5))`：

```lean
  have hcau : Cauchy y := fun ε hε => by
    have hq : 0 < (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1 := by grind
    obtain ⟨N, hN⟩ := inv_succ_small (show 0 < LinearOrderedField.min 1 (ε * ε * inv ((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1))
      from lt_min zero_lt_one (mul_pos (mul_pos hε hε) (inv_pos hq)))
    -- …
    generalize inv (natCast n + 1) = en at a a2 k en0
    generalize inv (natCast m + 1) = eM at b b2 k eM0
    -- …
    have hsq : norm (sub (y n) (y m)) * norm (sub (y n) (y m)) < ε * ε := by grind
```

計算：`2(d + e)² − 2d² = 4de + 2e² ≤ e(4d + 2)`（因為 `e < 1`）；兩項加起來 `< 2η(4d + 2) < η(8d + 5) = ε²`，其中 `η = ε²/(8d+5)`。`generalize` 把冗長的 `inv (natCast n + 1)` 換成新變數 `en`，讓 `grind` 看到的式子更簡單。最後從 `‖yₙ − yₘ‖² < ε²` 推出 `‖yₙ − yₘ‖ < ε`（用 `le_total` 分情況、`sq_le_sq'` 反證）。

**(5) 極限就是最近點。**

```lean
  obtain ⟨yl, hyl⟩ := hC y hcau
  have hK : K yl := hcl y yl (fun n => (hy n).1) hyl
  refine ⟨yl, hK, fun z hz => le_trans _ _ _ ?_ (hd_le z hz)⟩
  refine le_of_not_lt fun hlt => ?_
  obtain ⟨g, hg, hgd⟩ : ∃ g, 0 < g ∧ g + g = norm (sub x yl) - d := ⟨(norm (sub x yl) - d) * inv (1 + 1),
    half_pos' (by grind), half_add' _⟩
  obtain ⟨N1, hN1⟩ := hyl g hg
  obtain ⟨N2, hN2⟩ := inv_succ_small hg
  have t := norm_sub_le x (y (N1 + N2)) yl
  have := hN1 (N1 + N2) (by omega); have := hN2 (N1 + N2) (by omega); have := (hy (N1 + N2)).2
  grind
```

- 完備 ⇒ 極限 `yl`；閉 ⇒ `yl ∈ K`。
- 只需證 `‖x − yl‖ ≤ d`（再接 `d ≤ ‖x − z‖`，用 `le_trans`）。
- 反證：若 `‖x − yl‖ > d`，令 `2g = ‖x − yl‖ − d`。取夠大的 `n = N1 + N2`，`‖yₙ − yl‖ < g` 且 `1/(n+1) < g`，於是
  `‖x − yl‖ ≤ ‖x − yₙ‖ + ‖yₙ − yl‖ < (d + g) + g = ‖x − yl‖`，矛盾。`by omega` 證明 `N1 ≤ N1 + N2` 這類自然數不等式。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `HilbertVS.inner_add_right`、`inner_smul_right` | 內積對第二個變數也線性 | 用 `inner_comm` 換邊後套左側版本 |
| `HilbertVS.inner_neg_left` | `⟨−u, v⟩ = −⟨u, v⟩` | `−u = (−1)u` 再用 `inner_smul_left` |
| `HilbertVS.inner_sub_left`、`inner_sub_right` | `⟨u − v, w⟩ = ⟨u, w⟩ − ⟨v, w⟩`（及右側版） | 展開 `sub` 後用加法與負號版本 |
| `two_smul'` | `2x = x + x` | `add_smul` 與 `one_smul` |
| `add_sub_sub` | `(x − a) + (x − b) = (x + x) − (a + b)` | 展開後 `ac_rfl` |
| `norm_sub_sub_swap` | `‖(x − a) − (x − b)‖ = ‖a − b‖` | 第 97 章 `sub4` 重排後化簡 |
| `norm_two_smul` | `‖2w‖ = 2‖w‖` | `norm_smul` 與 `|2| = 2` |
| `sq_le_sq'` | `0 ≤ a ≤ b ⇒ a² ≤ b²` | 兩次單調乘法 + `grind` |

## 本章值得注意的 Lean 寫法

- **`class HilbertVS (V : Type) extends NormedVS V where …`**：用 `extends` 讓新的型別類別自動包含舊類別的所有欄位；凡是 `[HilbertVS V]` 的地方也自動可以當 `[NormedVS V]` 用。
- **集合寫成 λ 函式**：`(fun t => ∃ z, K z ∧ t = -norm (sub x z))` 就是集合 `{−‖x − z‖ : z ∈ K}`；`t ∈ s` 在本庫中就是 `s t`。
- **匿名建構子模式 `fun t ⟨z, _, hz⟩ => …`**：在 λ 的參數位置直接拆開 `∃` 與 `∧`。
- **`generalize e = x at h₁ h₂`**：把式子 `e` 在指定假設中替換成新變數 `x`，忘掉它的具體內容。常用來讓自動化 tactic（`grind`）面對比較短的式子。
- **`generalize hη : e = η at …`**：同上，但另外保留一條等式 `hη : e = η`，之後還能用。
- **`rw [← inner_self]`**：反向改寫（`←`）：把等式右邊的形狀換成左邊。
- **用上確界造下確界**：本庫只有 `completeness`（上確界公理），本章示範了取 `−‖x − z‖` 的上確界再取負號的標準技巧。

## 小結

本章定義了以賦範空間為底的內積空間 `HilbertVS`，證明平行四邊形律 `parallelogram`，並用它證明完備內積空間中閉（中點）凸集的最近點定理 `closest_point`：極小化序列靠平行四邊形律成為 Cauchy 數列，再由完備性與閉性取得最近點。下一章第 99 章 `Riesz` 會 import 本章，利用最近點得到正交投影，進而證明 Riesz 表示定理。
