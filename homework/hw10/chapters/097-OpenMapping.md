# 第 97 章　OpenMapping：開映射定理與有界逆定理

> 原始檔：`Minilib/OpenMapping.lean`（約 267 行）　依賴：`UniformBound`（第 96 章）、`BanachSeries`（第 93 章）　新增公理：無（本層零公理，但用到「完備」這個前提）

## 本章重點

這一章證明泛函分析的第二個大定理：**開映射定理**（open mapping theorem），本庫採用「定量形式」：

> 若 `V`、`W` 都是完備賦範空間（Banach 空間），`T : V → W` 是有界線性且**滿射**（onto，每個 `w` 都有人映到它），那麼存在常數 `K`，使得**每個** `w` 都有一個原像 `v`（`Tv = w`），而且這個原像不會太長：`‖v‖ ≤ K‖w‖`。

招牌定理是 `open_mapping`，以及它的直接推論 `bounded_inverse`（**有界逆定理**：有界線性雙射的反函數也是有界的）。證明分三步：用 Baire 定理找一顆「近似原像集」含的球（`approx_center`），伸縮到全空間（`approx_all`），再用「逐次逼近 + 絕對收斂級數」把近似解變成精確解。這是本庫泛函分析鏈中最長、最工程化的一個證明。

## 數學背景

### 名詞

- **滿射**（surjective）：`T` 的值域是整個 `W`。
- **單射**（injective）：`Tu = Tv ⇒ u = v`。又滿又單叫**雙射**（bijective），此時反函數 `T⁻¹` 存在。
- **開映射**：把開集映成開集的函式。等價說法是：`T(單位球)` 包含 `W` 中某顆以 0 為中心的球。本庫的定量形式「每個 `w` 有原像 `v` 且 `‖v‖ ≤ K‖w‖`」就是這件事換個說法：`W` 中半徑 `1/K` 的球裡每個點都是單位球裡某點的像。
- **有界逆定理**：若 `T` 是有界線性雙射，則存在 `K` 使 `‖v‖ ≤ K‖Tv‖`，也就是 `T⁻¹` 是有界（連續）的。這在有限維是理所當然的，但在無限維一點也不明顯——必須靠完備性。

### 紙筆證明（三步）

**第一步：Baire。** 定義
`Aₙ = {w : w 可以被 T(B̄(0, n)) 的點任意逼近}`，
也就是「長度 ≤ n 的向量的像」的閉包。每個 `Aₙ` 都是閉集，而且因為 `T` 是滿射，每個 `w` 都有原像 `v`，取 `n > ‖v‖` 就有 `w ∈ Aₙ`，所以 `W = ⋃ Aₙ`。`W` 完備，由 Baire 定理（第 95 章），某個 `A_N` 含一顆球 `B(c, r)`。

**第二步：平移與伸縮。**
- 平移（`approx_center`）：若 `‖y‖ < r`，則 `c + y` 和 `c` 都在 `B(c, r) ⊆ A_N`，分別找到近似原像 `v₁`、`v₂`，那 `v₁ − v₂`（長度 ≤ 2N）就是 `y` 的近似原像。所以 `B(0, r) ⊆ A_{2N}`。
- 伸縮（`approx_all`）：任意 `y` 先縮成 `sy`（長度 `r/2 < r`），找近似原像再放大回來。結論：每個 `y` 都能用長度 `≤ K₀‖y‖` 的向量的像任意逼近，`K₀ = 2N · 2/r = 4N/r`。

**第三步：逐次逼近（把「近似」變成「精確」）。** 給定 `w`：
- `y₀ = w`。找 `v₀`，`‖v₀‖ ≤ K₀‖y₀‖`、`‖Tv₀ − y₀‖ < ‖w‖/2`。
- `y₁ = y₀ − Tv₀`，`‖y₁‖ < ‖w‖/2`。找 `v₁`，`‖v₁‖ ≤ K₀‖y₁‖`、`‖Tv₁ − y₁‖ < ‖w‖/4`。
- 一般地 `y_{k+1} = y_k − Tv_k`，`‖y_k‖ ≤ ‖w‖/2ᵏ`、`‖v_k‖ ≤ K₀‖w‖/2ᵏ`。

於是 `Σ ‖v_k‖ ≤ K₀‖w‖(1 + 1/2 + 1/4 + …) = 2K₀‖w‖`，級數**絕對收斂**；`V` 完備，所以 `v = Σ v_k` 存在（第 93 章 `abs_convergent`）。又 `T(v₀ + … + v_{n−1}) = w − y_n → w`，由 `T` 連續得 `Tv = w`，而且 `‖v‖ ≤ 2K₀‖w‖`。

## 定義與符號

### `Approx`：可被近似

```lean
/-- `w` 可被 `T(B̄(0, n))` 任意逼近。 -/
def Approx (T : V → W) (n : Real) (w : W) : Prop := ∀ ε, 0 < ε → ∃ v, norm v ≤ n ∧ norm (sub (T v) w) < ε
```

`Approx T n w`：對任何誤差 `ε > 0`，都能找到長度 `≤ n` 的 `v`，使 `Tv` 和 `w` 距離 `< ε`。把 `Approx T n` 看成 `W` 的子集（謂詞），就是上面的 `Aₙ`。

### 兩個型別類別實例

```lean
instance addAssoc' : Std.Associative (NormedVS.add : W → W → W) := ⟨NormedVS.add_assoc⟩
instance addComm' : Std.Commutative (NormedVS.add : W → W → W) := ⟨NormedVS.add_comm⟩
```

告訴 Lean「`add` 滿足結合律與交換律」。宣告後，`ac_rfl` 這個 tactic 就能自動證明「只差在加法順序與括號」的等式（例如 `sub4`、`add_sub_assoc'`）。

其餘沿用：第 87 章 `BoundedLinear`、`Tendsto`、`Complete`；第 95 章 `SeqClosed`、`baire`、`pow2R`、`inv_succ_small`；第 93 章 `vsum`（向量部分和 `vsum u n = u 0 + … + u (n−1)`）與 `abs_convergent`；第 18 章 `partialSum`（實數部分和）、`HasSum`、`hasSum_of_nonneg_bdd`。

## 招牌定理精講

### 定理：`Minilib.Functional.approx_all`

- **Lean 敘述**：

```lean
theorem approx_all {T : V → W} {C : Real} (hT : BoundedLinear T C) {M r : Real} (hM : 0 ≤ M) (hr : 0 < r)
    (hb : ∀ y, norm y < r → Approx T M y) :
    ∀ y ε, 0 < ε → ∃ v, norm v ≤ M * ((1 + 1) * inv r) * norm y ∧ norm (sub (T v) y) < ε := by
```

- **白話翻譯**：`T` 有界線性；`M ≥ 0`、`r > 0`；假設 `hb`：球 `B(0, r)` 裡每個 `y` 都能被 `T(B̄(0, M))` 任意逼近。結論：**任何** `y` 與任何 `ε > 0`，都存在 `v` 使 `‖v‖ ≤ (2M/r)‖y‖` 且 `‖Tv − y‖ < ε`。

- **證明思路**：
  - 若 `y = 0`：取 `v = 0`，`T0 = 0`，兩個條件都顯然成立。
  - 若 `y ≠ 0`：令 `s = r/(2‖y‖)`，則 `‖sy‖ = r/2 < r`。對 `sy` 以誤差 `sε` 套用 `hb`，得到 `v'`，`‖v'‖ ≤ M`、`‖Tv' − sy‖ < sε`。取 `v = v'/s`：`‖v‖ ≤ M/s = (2M/r)‖y‖`，`‖Tv − y‖ = ‖Tv' − sy‖/s < ε`。

- **Lean 證明逐段解說**：

```lean
  intro y ε hε
  rcases em (norm y = 0) with z | z
  · have hy : y = zero := norm_eq_zero y z
    refine ⟨zero, by rw [norm_zero'']; have := norm_nonneg y; rw [z, mul_zero]; exact LinearOrderedField.le_refl _, ?_⟩
    rw [lin_zero hT, hy, sub_self', norm_zero'']; exact hε
```

`y = 0` 的情形：`norm_eq_zero` 是範數公理（`‖y‖ = 0 ⇒ y = 0`），`lin_zero` 說線性算子把 0 映到 0。

```lean
  have hny : 0 < norm y := ⟨norm_nonneg y, fun e => z e.symm⟩
  have h2y : 0 < (1 + 1) * norm y := by grind
  obtain ⟨s, hs, hsd⟩ : ∃ s, 0 < s ∧ s = r * inv ((1 + 1) * norm y) := ⟨_, mul_pos hr (inv_pos h2y)⟩
  -- …（省略：證明 s‖y‖ + s‖y‖ = r，從而 ‖sy‖ < r）
  obtain ⟨v', hv', hv'e⟩ := hb (smul s y) hys (s * ε) (mul_pos hs hε)
```

`hny` 直接用 `<` 的定義（`≤ ∧ ≠`）湊出來。定義縮放倍率 `s`，套用 `hb` 得到 `v'`。

```lean
  refine ⟨smul (inv s) v', ?_, ?_⟩
  · rw [norm_smul, abs_of_nonneg (le_of_lt (inv_pos hs))]
    -- …（證明 inv s = 2‖y‖/r，再相乘）
    rw [hinv] at m ⊢; grind
  · rw [hT.map_smul, show y = smul (inv s) (smul s y) by rw [← NormedVS.mul_smul, is', one_smul], ← smul_sub'',
      norm_smul, abs_of_nonneg (le_of_lt (inv_pos hs))]
    have := mul_lt_mul_left hv'e (inv_pos hs)
    rw [show inv s * (s * ε) = (inv s * s) * ε by grind, is', one_mul] at this
    exact this
```

候選答案是 `v = s⁻¹ v'`。第一個目標（長度）用 `calc` 算出 `s⁻¹ = 2‖y‖/r`（`hinv`）。第二個目標（誤差）是一串改寫：`T(s⁻¹v') = s⁻¹Tv'`、把 `y` 寫成 `s⁻¹(sy)`、合併成 `s⁻¹(Tv' − sy)`、取範數得 `s⁻¹‖Tv' − sy‖`，再由 `‖Tv' − sy‖ < sε` 兩邊乘 `s⁻¹`。

### 定理：`Minilib.Functional.open_mapping`

- **Lean 敘述**：

```lean
theorem open_mapping (hV : Complete V) (hW : Complete W) {T : V → W} {C : Real} (hT : BoundedLinear T C)
    (hsurj : ∀ w, ∃ v, T v = w) : ∃ K, ∀ w, ∃ v, T v = w ∧ norm v ≤ K * norm w := by
```

- **白話翻譯**：`V`、`W` 完備；`T` 是有界線性算子；`hsurj`：`T` 是滿射。結論：存在常數 `K`，使每個 `w ∈ W` 都有原像 `v`（`Tv = w`）且 `‖v‖ ≤ K‖w‖`。

- **證明思路**：見「數學背景」三步。最終常數是 `K = 2K₀`，其中 `K₀ = 2N · (2/r)`。

- **Lean 證明逐段解說**：

**(1) Baire 找球，平移、伸縮。**

```lean
  obtain ⟨N, c, r, hr, hball⟩ := baire hW (F := fun n w => Approx T (natCast n) w) (fun n => approx_closed T _)
    (fun w => by
      obtain ⟨v, hv⟩ := hsurj w
      obtain ⟨n, hn⟩ := archimedean (norm v)
      exact ⟨n, fun ε hε => ⟨v, le_of_lt hn, by rw [hv, sub_self', norm_zero'']; exact hε⟩⟩)
  have hM : 0 ≤ (natCast N : Real) + natCast N := by have := natCast_nonneg N; grind
  have A := approx_all hT hM hr (approx_center hT hball hr)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = ((natCast N : Real) + natCast N) * ((1 + 1) * inv r) := ⟨_, rfl⟩
```

- Baire 套用在 `W` 上，集合族 `Aₙ = Approx T n`；閉集條件是 `approx_closed`；覆蓋條件：`w` 的真正原像 `v` 本身就是誤差 0 的近似（`‖Tv − w‖ = 0 < ε`）。
- `approx_center` 把「`B(c, r) ⊆ A_N`」平移成「`B(0, r) ⊆ A_{2N}`」，接著 `approx_all` 伸縮到全空間。`A` 的內容是：每個 `y`、每個 `ε`，都有 `v`，`‖v‖ ≤ K₀‖y‖` 且 `‖Tv − y‖ < ε`。

**(2) 取 `K = 2K₀`，處理 `w = 0`。** `refine ⟨K0 * (1 + 1), fun w => ?_⟩` 後，用 `em (norm w = 0)` 分情況；`w = 0` 時取 `v = 0`。

**(3) 逐次逼近序列。**

```lean
  let ch : W → Nat → V := fun y k => Classical.choose (A y _ (heps k))
  have chs : ∀ y k, norm (ch y k) ≤ K0 * norm y ∧ norm (sub (T (ch y k)) y) < norm w * inv (pow2R (k + 1)) :=
    fun y k => Classical.choose_spec (A y _ (heps k))
  let ys : Nat → W := fun k => Nat.rec w (fun k y => sub y (T (ch y k))) k
  have ys0 : ys 0 = w := rfl
  have ysS : ∀ k, ys (k + 1) = sub (ys k) (T (ch (ys k) k)) := fun k => rfl
  let vk : Nat → V := fun k => ch (ys k) k
```

- `ch y k`：「`y` 在第 `k` 步的近似原像」，誤差要求是 `‖w‖/2^{k+1}`。用 `Classical.choose` 從 `A` 的存在性中挑出來。
- `ys`：殘差序列，`y₀ = w`、`y_{k+1} = y_k − T(ch y_k k)`。這裡直接用 `Nat.rec`（自然數的遞迴原理）在 `let` 中定義遞迴序列；`ys0`、`ysS` 兩條等式都能用 `rfl`（依定義成立）證明。
- `vk k`：第 `k` 個修正量。

**(4) 估計。**

```lean
  have hys : ∀ k, norm (ys k) ≤ norm w * inv (pow2R k) := by
    intro k; induction k with
    | zero => -- …（‖w‖ ≤ ‖w‖ · 1⁻¹）
    | succ k _ => rw [ysS, norm_sub_comm]; exact le_of_lt (chs (ys k) k).2
  have hvk : ∀ k, norm (vk k) ≤ K0 * norm w * inv (pow2R k) := fun k => by
    have a := (chs (ys k) k).1; have b := mul_le_mul_left (hys k) K0 hK0p; grind
```

`hys`：殘差 `‖y_k‖ ≤ ‖w‖/2ᵏ`（`k+1` 情形正好是 `ch` 的誤差保證）。`hvk`：`‖v_k‖ ≤ K₀‖y_k‖ ≤ K₀‖w‖/2ᵏ`。

```lean
  have hbd : ∀ n, partialSum (fun k => norm (vk k)) n ≤ K0 * norm w * (1 + 1) := fun n => by
    have h1 := partialSum_le_on' (fun k => hvk k) n
    -- …（提出常數 K₀‖w‖，再用 geom_inv2：Σ_{k<n} 1/2ᵏ + 2/2ⁿ = 2）
    grind
  obtain ⟨S, hS, _⟩ := hasSum_of_nonneg_bdd (fun k => norm_nonneg (vk k)) ⟨_, hbd⟩
  obtain ⟨L, hL⟩ := abs_convergent hV hS
```

`hbd`：部分和 `Σ_{k<n} ‖v_k‖ ≤ 2K₀‖w‖`，用到等比級數恆等式 `geom_inv2`。單調有界 ⇒ 實數級數收斂（`hasSum_of_nonneg_bdd`），再由 `V` 完備，絕對收斂 ⇒ 向量級數收斂（`abs_convergent`），極限記為 `L`。

**(5) 證明 `T L = w`。**

```lean
  have hTv : ∀ n, T (vsum vk n) = sub w (ys n) := by
    intro n; induction n with
    | zero => show T zero = sub w w; rw [lin_zero hT, sub_self']
    | succ n ih => show T (add (vsum vk n) (vk n)) = sub w (ys (n + 1)); rw [hT.map_add, ih, ysS, add_sub_assoc']
```

`hTv`：望遠鏡式（telescoping）恆等式 `T(v₀ + … + v_{n−1}) = w − y_n`。接著：
- `hTL`：`T` 是 Lipschitz 的，所以部分和 `→ L` 推出 `T(部分和) → TL`（和第 96 章 `level_closed` 同樣用 `|C| + 1` 的技巧）。
- `hW'`：`‖T(部分和) − w‖ = ‖y_n‖ ≤ ‖w‖/2ⁿ ≤ ‖w‖/(n+1) → 0`，所以 `T(部分和) → w`。其中 `h4` 證明 `1/2ⁿ ≤ 1/(n+1)`（由 `pow2R_ge`：`n+1 ≤ 2ⁿ`）。
- `tendsto_unique hTL hW'`：極限唯一，所以 `TL = w`。

**(6) 長度估計。**

```lean
  refine ⟨L, tendsto_unique hTL hW', ?_⟩
  have := norm_le_of_tendsto (x := zero) (a := K0 * norm w * (1 + 1)) hL ⟨0, fun m _ => by
    rw [norm_sub_comm, norm_sub_zero']; exact le_trans _ _ _ (norm_vsum_le vk m) (hbd m)⟩
  rw [norm_sub_comm, norm_sub_zero'] at this
  grind
```

每個部分和的長度 `≤ Σ‖v_k‖ ≤ 2K₀‖w‖`（`norm_vsum_le` 是向量版三角不等式），由 `norm_le_of_tendsto`（第 94 章），極限 `L` 也滿足 `‖L‖ ≤ 2K₀‖w‖`。

### 定理：`Minilib.Functional.bounded_inverse`

- **Lean 敘述**：

```lean
theorem bounded_inverse (hV : Complete V) (hW : Complete W) {T : V → W} {C : Real} (hT : BoundedLinear T C)
    (hsurj : ∀ w, ∃ v, T v = w) (hinj : ∀ u v, T u = T v → u = v) : ∃ K, ∀ v, norm v ≤ K * norm (T v) := by
```

- **白話翻譯**：多加一個前提 `hinj`（`T` 是單射），則存在 `K` 使 `‖v‖ ≤ K‖Tv‖`——也就是反函數 `T⁻¹` 有界，界為 `K`。

- **證明思路**：對 `Tv` 套用開映射定理，得到某個原像 `v'` 滿足 `‖v'‖ ≤ K‖Tv‖`；由單射，`v' = v`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨K, hK⟩ := open_mapping hV hW hT hsurj
  refine ⟨K, fun v => ?_⟩
  obtain ⟨v', hv', hb⟩ := hK (T v)
  have e := hinj v' v hv'; rw [e] at hb; exact hb
```

四行就完成：所有困難都已經在 `open_mapping` 裡處理掉了。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `half_pos'`、`half_add'` | `ε > 0 ⇒ ε/2 > 0`；`ε/2 + ε/2 = ε` | `mul_pos`／`mul_inv_cancel` 改寫 |
| `sub_sub_sub'` | `(a − c) − (b − c) = a − b` | 展開 `sub` 後用加法公理改寫 |
| `approx_closed` | `Aₙ = Approx T n` 是閉集 | 極限的 `ε/2` 鄰域內取一項，再用該項的 `ε/2` 近似，三角不等式 |
| `norm_sub_zero'`、`lin_zero` | `‖w − 0‖ = ‖w‖`；線性算子 `T 0 = 0` | 代數改寫；`T(0·0) = 0·T0` |
| `sub4` | `(a − b) − (d − c) = (a − d) − (b − c)` | 展開後 `ac_rfl` |
| `norm_sub_le'` | `‖x − z‖ ≤ ‖x‖ + ‖z‖` | `norm_add` 加 `‖−z‖ = ‖z‖` |
| `approx_center` | `B(c, r) ⊆ A_N ⇒ B(0, r) ⊆ A_{2N}` | 兩個近似原像相減 `v₁ − v₂`，`sub4` 重排後三角不等式 |
| `smul_sub''` | `c(u − v) = cu − cv` | 第 87 章 `smul_sub'` 反向 |
| `partialSum_le_on'`、`partialSum_cmul'` | 逐項 `≤` 則部分和 `≤`；常數可提出部分和 | 對 `n` 結構遞迴 |
| `pow2R_pos`、`inv_pow2R_succ` | `2ᵏ > 0`；`1/2^{n+1} + 1/2^{n+1} = 1/2ⁿ` | `pow2R_ge`；`calc` 乘 1 技巧 |
| `geom_inv2` | `Σ_{k<n} 1/2ᵏ + 2/2ⁿ = 2`（等比級數有限和） | 對 `n` 歸納，配合 `inv_pow2R_succ` |
| `norm_vsum_le` | `‖Σ_{k<n} u_k‖ ≤ Σ_{k<n} ‖u_k‖` | 對 `n` 歸納 + 三角不等式 |
| `add_sub_assoc'`、`sub_sub_self'` | `(w − y) + t = w − (y − t)`；`(w − y) − w = −y` | `ac_rfl`／加法公理改寫 |

## 本章值得注意的 Lean 寫法

- **`ac_rfl` 與 `Std.Associative` / `Std.Commutative` 實例**：`ac_rfl` 會自動證明「兩邊只差在結合／交換順序」的等式，但前提是 Lean 知道該運算有結合律、交換律，所以本章先宣告 `addAssoc'`、`addComm'` 兩個實例。
- **`Nat.rec w (fun k y => …) k`**：直接使用自然數的遞迴子（recursor）在證明中定義遞迴序列，不必另寫頂層 `def`。好處是 `ys 0 = w`、`ys (k+1) = …` 都依定義成立（`rfl`）。
- **`let ch := fun y k => Classical.choose (…)`**：把「每一步都存在近似原像」變成一個具體的選擇函式；`chs` 用 `Classical.choose_spec` 記下它的性質。
- **`show T zero = sub w w`**：在歸納的基底情形，先把目標改成定義展開後的形式（`vsum vk 0 = zero`、`ys 0 = w`），才能 `rw`。
- **`rw [show (fun k => …) = fun k => … from rfl, partialSum_cmul' …]`**：先把 λ 函式改寫成可被引理比對的形狀（`(K0 * norm w) * inv (pow2R k)`），再套用提出常數的引理。
- **`tendsto_unique`**：極限唯一性（第 87 章），本章用它從「`T(部分和) → TL`」與「`T(部分和) → w`」得出 `TL = w`。

## 小結

本章證明了開映射定理 `open_mapping`（定量形式：滿射的有界線性算子有「長度受控」的原像）與其推論有界逆定理 `bounded_inverse`。證明串起了前幾章的工具：Baire 範疇定理（第 95 章）、絕對收斂級數在 Banach 空間收斂（第 93 章）、`norm_le_of_tendsto`（第 94 章）。下一章第 98 章 `Hilbert` 會 import 本章，轉向帶內積的 Hilbert 空間。
