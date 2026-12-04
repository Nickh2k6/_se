# 第 99 章　Riesz：正交投影與 Riesz 表示定理

> 原始檔：`Minilib/Riesz.lean`（約 133 行）　依賴：`Hilbert`（第 98 章）　新增公理：無（本層零公理，但用到「`V` 完備」這個前提）

## 本章重點

本章在 Hilbert 空間上證明兩件大事：

1. **正交投影存在**（`projection`）：對任何閉線性子空間 `N` 與任何向量 `x`，都能把 `x` 拆成「`N` 裡的一塊 `y`」加上「與 `N` 垂直的一塊 `x − y`」。關鍵引理 `proj_orth'` 說：最近點一定給出垂直的差。
2. **Riesz 表示定理**（`riesz`）：完備內積空間上的每個**有界線性泛函** `f`（把向量變成實數的線性、有界函式）都可以寫成「和某個固定向量 `z` 做內積」：`f(v) = ⟨v, z⟩`。

Riesz 表示定理是 Hilbert 空間理論的招牌結果：它說 Hilbert 空間的「對偶空間」就是它自己。下一章第 100 章 `Parseval` 會 import 本章。

## 數學背景

### 正交投影

在 `ℝ³` 中，把向量 `x` 投影到一個過原點的平面 `N` 上，得到 `y ∈ N`，而且 `x − y` 垂直於平面。投影點 `y` 也正是平面上離 `x` 最近的點。本章把這個圖像推廣到無限維：

- **線性子空間**：包含 0、對加法和純量乘法封閉的子集合。
- **正交**（orthogonal，垂直）：`⟨u, v⟩ = 0`。寫成 `u ⊥ v`。
- 證明分兩步：先用上一章的最近點定理找到 `y`（子空間一定是凸的），再證「最近 ⇒ 垂直」。

**「最近 ⇒ 垂直」的直覺**：如果 `x − y` 和子空間中某個方向 `k` 不垂直，那就沿著 `k` 稍微移動 `y`（變成 `y + tk`），可以讓距離變得更小，和「最近」矛盾。精確計算：

`‖(x − y) − tk‖² = ‖x − y‖² − 2t⟨x − y, k⟩ + t²‖k‖²`。

當 `t` 很小且和 `⟨x − y, k⟩` 同號時，`−2t⟨…⟩` 這一項壓過 `t²‖k‖²`，距離就變小了。

### 線性泛函與 Riesz 表示定理

- **線性泛函**（linear functional）：線性函式 `f : V → ℝ`。例如在 `ℝ³` 上 `f(v) = 2v₁ − v₂ + 5v₃`。
- **有界**：`|f(u)| ≤ C‖u‖`，等價於 `f` 連續。
- 在 `ℝ³` 上，`f(v) = 2v₁ − v₂ + 5v₃` 就是 `v · (2, −1, 5)`——每個線性泛函都是「和某個向量做點積」。Riesz 定理說在任何 Hilbert 空間都一樣。

**紙筆證明**：
1. 若 `f ≡ 0`，取 `z = 0`。
2. 否則 `f` 的零空間 `ker f = {v : f(v) = 0}` 是一個**閉**的真子空間（閉是因為 `f` 有界、連續）。
3. 取 `x₀` 使 `f(x₀) ≠ 0`，把它投影到 `ker f` 上得 `y`；令 `w = x₀ − y`，則 `w ⊥ ker f`，且 `f(w) = f(x₀) ≠ 0`。
4. 對任何 `v`，向量 `v − (f(v)/f(w))·w` 落在 `ker f` 中，所以和 `w` 垂直：`⟨v, w⟩ = (f(v)/f(w))·⟨w, w⟩`。
5. 取 `z = (f(w)/⟨w, w⟩)·w`，就有 `⟨v, z⟩ = f(v)`。

## 定義與符號

### `Subsp`：閉線性子空間

```lean
/-- 閉線性子空間。 -/
structure Subsp (N : V → Prop) : Prop where
  zero_mem : N zero
  add_mem : ∀ u v, N u → N v → N (add u v)
  smul_mem : ∀ (c : Real) u, N u → N (smul c u)
  closed : SeqClosed N
```

- `N : V → Prop` 是一個子集合（謂詞）。
- `zero_mem`：零向量在 `N` 裡。
- `add_mem`：兩個 `N` 中向量的和仍在 `N`。
- `smul_mem`：`N` 中向量的純量倍仍在 `N`。
- `closed`：`N` 是（序列）閉集（第 95 章 `SeqClosed`）。
- 結構宣告為 `: Prop`，表示它是一個「性質」，各欄位是證明。

其餘沿用第 98 章的 `HilbertVS`（`inner`、`inner_self` 等）、`closest_point`、`sq_le_sq'`。

## 招牌定理精講

### 定理：`Minilib.Functional.proj_orth'`

- **Lean 敘述**：

```lean
theorem proj_orth' {N : V → Prop} (hN : Subsp N) {x y : V} (hy : N y)
    (hmin : ∀ z, N z → norm (sub x y) ≤ norm (sub x z)) : ∀ k, N k → inner (sub x y) k = 0 := by
```

- **白話翻譯**：`N` 是閉線性子空間，`y ∈ N`，且 `y` 是 `N` 中離 `x` 最近的點（`hmin`）。則對每個 `k ∈ N`，`⟨x − y, k⟩ = 0`，即 `x − y ⊥ N`。

- **證明思路**：記 `a = ⟨x − y, k⟩`、`b = ⟨k, k⟩ ≥ 0`。因為 `y + tk ∈ N`，由最近性
  `‖x − y‖² ≤ ‖(x − y) − tk‖² = ‖x − y‖² − 2ta + t²b`，所以 `2ta ≤ t²b`。
  巧妙地取 `t = a/(b + 1)`（分母 `b + 1 > 0`，避免 `b = 0` 時不能除）：
  - `t(b + 1) = a`，所以 `t²b = ta − t²`；
  - 代入得 `2ta ≤ ta − t²`，即 `ta + t² ≤ 0`；
  - 但 `ta = t²(b + 1) ≥ 0`，所以 `t² = 0`，`t = 0`，`a = t(b+1) = 0`。

- **Lean 證明逐段解說**：

```lean
  intro k hk
  obtain ⟨a, ha⟩ : ∃ a, a = inner (sub x y) k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = inner k k := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb, inner_self]; exact sq_nonneg _
  have hq : 0 < b + 1 := by grind
  obtain ⟨t, ht⟩ : ∃ t, t = a * inv (b + 1) := ⟨_, rfl⟩
```

替 `a`、`b`、`t` 取名。`b ≥ 0` 因為 `⟨k, k⟩ = ‖k‖²`。

```lean
  have hz := hmin (add y (smul t k)) (hN.add_mem _ _ hy (hN.smul_mem t k hk))
  rw [sub_add_smul] at hz
  have hsq := sq_le_sq' (norm_nonneg _) hz
  rw [← inner_self, ← inner_self, inner_sub_smul, ← ha, ← hb] at hsq
```

- `y + tk ∈ N`（子空間封閉性），所以 `hz : ‖x − y‖ ≤ ‖x − (y + tk)‖`。
- `sub_add_smul` 改寫成 `‖(x − y) − tk‖`；`sq_le_sq'` 平方。
- 把範數平方換回內積，再用 `inner_sub_smul`（`⟨w − tk, w − tk⟩ = ⟨w,w⟩ − 2t⟨w,k⟩ + t²⟨k,k⟩`）展開。此時 `hsq` 就是 `⟨w,w⟩ ≤ ⟨w,w⟩ − 2ta + t²b`。

```lean
  have ib := mul_inv_cancel (b + 1) (fun e => hq.2 e.symm)
  have e1 : t * (b + 1) = a := by rw [ht, show a * inv (b + 1) * (b + 1) = a * ((b + 1) * inv (b + 1)) by grind, ib, mul_one]
  have e2 : t * t * b = t * a - t * t := by
    have : t * t * (b + 1) = t * a := by rw [show t * t * (b + 1) = t * (t * (b + 1)) by grind, e1]
    grind
  have h1 : t * a + t * t ≤ 0 := by grind
  have hta : 0 ≤ t * a := by
    have : t * a = t * t * (b + 1) := by rw [← e1]; grind
    rw [this]; exact mul_nonneg (sq_nonneg t) (le_of_lt hq)
  have htt : t * t = 0 := by have := sq_nonneg t; grind
  rcases mul_eq_zero _ _ htt with h | h <;> · rw [← ha, ← e1, h]; grind
```

逐行對應紙筆證明：`e1`（`t(b+1) = a`）、`e2`（`t²b = ta − t²`）、`h1`（`ta + t² ≤ 0`）、`hta`（`ta ≥ 0`）、`htt`（`t² = 0`）。最後 `mul_eq_zero` 從 `t·t = 0` 得 `t = 0`（兩種情況都是 `t = 0`），代回 `a = t(b+1) = 0`。`<;>` 表示「對前一步產生的每個目標都執行後面的 tactic」。

### 定理：`Minilib.Functional.projection`

- **Lean 敘述**：

```lean
theorem projection (hC : Complete V) {N : V → Prop} (hN : Subsp N) (x : V) :
    ∃ y, N y ∧ ∀ k, N k → inner (sub x y) k = 0 := by
```

- **白話翻譯**：完備內積空間中，對閉線性子空間 `N` 與任意 `x`，存在 `y ∈ N` 使 `x − y` 垂直於 `N` 中所有向量。`y` 就是 `x` 在 `N` 上的正交投影。

- **Lean 證明逐段解說**：

```lean
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
  obtain ⟨y, hy, hmin⟩ := closest_point hC ⟨zero, hN.zero_mem⟩ (fun u v hu hv =>
    ⟨smul (inv (1 + 1)) (add u v), hN.smul_mem _ _ (hN.add_mem _ _ hu hv), by rw [← NormedVS.mul_smul, i2, NormedVS.one_smul]⟩)
    hN.closed x
  exact ⟨y, hy, proj_orth' hN hy hmin⟩
```

套用第 98 章的 `closest_point`，需要提供：非空（`0 ∈ N`）、中點凸（中點 `½(u + v)` 由封閉性在 `N` 中，且 `2·½(u+v) = u + v`）、閉。得到最近點 `y` 後，交給 `proj_orth'`。

### 定理：`Minilib.Functional.riesz`

- **Lean 敘述**：

```lean
theorem riesz (hC : Complete V) {f : V → Real} {C : Real} (hadd : ∀ u v, f (add u v) = f u + f v)
    (hsm : ∀ (c : Real) u, f (smul c u) = c * f u) (hb : ∀ u, abs (f u) ≤ C * norm u) : ∃ z, ∀ v, f v = inner v z := by
```

- **白話翻譯**：
  - `hC`：`V` 完備（Hilbert 空間）。
  - `f : V → Real`：一個泛函；`hadd`、`hsm`：`f` 線性；`hb`：`f` 有界（`|f(u)| ≤ C‖u‖`）。
  - 結論：存在向量 `z`，使 `f(v) = ⟨v, z⟩` 對所有 `v` 成立。

- **證明思路**：見「數學背景」五步。

- **Lean 證明逐段解說**：

**(1) 基本性質與 `f ≡ 0` 的情形。**

```lean
  have fsub : ∀ u v, f (sub u v) = f u - f v := fun u v => by
    unfold sub; rw [hadd, neg_eq_smul, hsm]; grind
  have f0 : f zero = 0 := by rw [show (zero : V) = smul 0 zero from (smul_zero_eq zero).symm, hsm]; grind
  rcases em (∀ v, f v = 0) with hz | hz
  · exact ⟨zero, fun v => by rw [hz v, inner_zero_right']⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, f x0 ≠ 0 := by
    rcases em (∃ x0, f x0 ≠ 0) with h | h
    · exact h
    · exact absurd (fun v => Classical.byContradiction fun hv => h ⟨v, hv⟩) hz
```

`fsub`：`f(u − v) = f(u) − f(v)`；`f0`：`f(0) = 0`。若 `f` 處處為 0，取 `z = 0`。否則用古典邏輯從「不是處處為 0」得到具體的 `x0`。

**(2) `ker f` 是閉子空間。**

```lean
  have hN : Subsp (fun v => f v = 0) := ⟨f0, fun u v hu hv => by show f _ = 0; rw [hadd, hu, hv]; grind,
    fun c u hu => by show f _ = 0; rw [hsm, hu]; grind, fun u L hu hL => by
      show f L = 0
      refine Classical.byContradiction fun hne => ?_
      -- …（若 f L ≠ 0：取 n 使 ‖uₙ − L‖ < |f L|/(|C|+1)，
      --    則 |f L| = |f(uₙ − L)| ≤ C‖uₙ − L‖ < |f L|，矛盾）
      grind⟩
```

用匿名建構子 `⟨…, …, …, …⟩` 依序提供 `Subsp` 的四個欄位。前三個是線性的直接結果；第四個（閉）用反證：`f(uₙ) = 0` 所以 `f(uₙ − L) = −f(L)`，有界性給 `|f(L)| ≤ C‖uₙ − L‖`，而 `‖uₙ − L‖` 可以任意小，矛盾。和第 96 章一樣用 `|C| + 1` 當安全的分母。

**(3) 投影、取 `w`。**

```lean
  obtain ⟨y, hy, horth⟩ := projection hC hN x0
  obtain ⟨w, hw⟩ : ∃ w, w = sub x0 y := ⟨_, rfl⟩
  have hfw : f w = f x0 := by rw [hw, fsub, hy]; grind
  have hww : inner w w ≠ 0 := fun e => by
    rw [inner_self] at e
    have : norm w = 0 := by rcases mul_eq_zero _ _ e with h | h <;> exact h
    have := norm_eq_zero w this; rw [this, f0] at hfw; exact hx0 hfw.symm
```

- `y` 是 `x0` 在 `ker f` 上的投影，`horth`：`w = x0 − y` 垂直於 `ker f`。
- `hfw`：`f(w) = f(x0) − f(y) = f(x0)`（因為 `y ∈ ker f`）。
- `hww`：`⟨w, w⟩ ≠ 0`；否則 `‖w‖ = 0`、`w = 0`、`f(x0) = f(w) = 0`，矛盾。

**(4) 給出 `z` 並驗證。**

```lean
  refine ⟨smul (f w * inv (inner w w)) w, fun v => ?_⟩
  have hu : f (sub v (smul (f v * inv (f w)) w)) = 0 := by
    rw [fsub, hsm, show f v * inv (f w) * f w = f v * (f w * inv (f w)) by grind, ifw]; grind
  have h1 := horth _ hu
  rw [← hw, inner_comm, inner_sub_left, inner_smul_left] at h1
  rw [inner_smul_right]
  have : inner v w = f v * inv (f w) * inner w w := by grind
  rw [this, show f w * inv (inner w w) * (f v * inv (f w) * inner w w)
    = f v * (f w * inv (f w)) * (inner w w * inv (inner w w)) by grind, ifw, iww]; grind
```

- `z = (f(w)/⟨w,w⟩)·w`。
- `hu`：`v − (f(v)/f(w))·w ∈ ker f`。
- `h1`：它和 `w` 垂直；展開得 `⟨v, w⟩ − (f(v)/f(w))⟨w, w⟩ = 0`。
- 目標 `f v = ⟨v, z⟩`：`⟨v, z⟩ = (f(w)/⟨w,w⟩)·⟨v, w⟩ = (f(w)/⟨w,w⟩)·(f(v)/f(w))·⟨w,w⟩ = f(v)`，重排後用 `ifw`、`iww`（`f(w)·f(w)⁻¹ = 1`、`⟨w,w⟩·⟨w,w⟩⁻¹ = 1`）消掉。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `sub_add_smul` | `x − (y + tk) = (x − y) − tk` | 展開 `sub` 後 `ac_rfl` |
| `inner_sub_smul` | `⟨w − tk, w − tk⟩ = ⟨w,w⟩ − 2t⟨w,k⟩ + t²⟨k,k⟩` | 內積的線性展開 + `grind` |
| `inner_zero_right'` | `⟨v, 0⟩ = 0` | `0 = 0·0` 再用 `inner_smul_right` |

## 本章值得注意的 Lean 寫法

- **`structure Subsp (N : V → Prop) : Prop where …`**：值為 `Prop` 的結構，就是把好幾個條件綁在一起的「性質包」。用 `hN.add_mem`、`hN.closed` 取出各欄位。建構時可用匿名建構子 `⟨f0, …, …, …⟩` 按欄位順序填入。
- **`Classical.byContradiction fun hne => ?_`**：古典反證法：要證 `P`，假設 `¬P`（命名為 `hne`）推出 `False`。
- **`rcases … with h | h <;> · tac`**：`<;>` 把後面的 tactic 套到前面所有產生的目標上；`·` 是聚焦單一目標的記號。
- **`obtain ⟨a, ha⟩ : ∃ a, a = expr := ⟨_, rfl⟩`**：替長算式取短名，本章用它定義 `a`、`b`、`t`、`w`。
- **`show f _ = 0`**：子空間 `fun v => f v = 0` 套到某個向量上時，目標會是 `(fun v => f v = 0) (add u v)` 這樣的形式；`show` 把它整理成 `f (add u v) = 0`（`_` 讓 Lean 自己填）。
- **避免除以零的技巧**：`proj_orth'` 中取 `t = a/(b + 1)` 而不是常見的 `t = a/b`，就不必另外處理 `b = 0`（即 `k = 0`）的情形。

## 小結

本章證明了最近點 ⇒ 正交（`proj_orth'`）、正交投影存在（`projection`），以及 Hilbert 空間的招牌結果 Riesz 表示定理（`riesz`）：每個有界線性泛函都是和某個固定向量的內積。證明的關鍵是把 `x₀` 投影到 `ker f` 上，得到一個與 `ker f` 垂直的非零向量 `w`。下一章第 100 章 `Parseval` 會 import 本章，繼續處理標準正交族與 Parseval 等式。
