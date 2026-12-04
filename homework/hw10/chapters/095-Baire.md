# 第 95 章　Baire：Baire 範疇定理

> 原始檔：`Minilib/Baire.lean`（約 195 行）　依賴：`BoundedOps`（第 94 章）　新增公理：無（本層零公理，但用到「完備」這個前提）

## 本章重點

這一章證明泛函分析的三大支柱之一的地基：**Baire 範疇定理**（Baire category theorem）。結論是：

> 在一個**完備**的賦範空間裡，如果整個空間被可數多個「閉集」`F₀, F₁, F₂, …` 蓋滿，那麼其中**至少有一個 `Fₙ` 含有一顆開球**。

招牌定理是 `baire`，輔助的關鍵一步是 `avoid_ball`（在任何球裡都能找到一顆避開某個「瘦」閉集的小閉球）。這個定理本身看起來很抽象，但它是下一章 `UniformBound`（一致有界原理，第 96 章）以及第 97 章 `OpenMapping`（開映射定理）的發動機。

## 數學背景

### 名詞先說清楚

- **賦範空間**（normed vector space）：一個向量空間，每個向量 `v` 有一個「長度」`‖v‖`（範數），滿足 `‖v‖ ≥ 0`、`‖cv‖ = |c|‖v‖`、三角不等式 `‖u + v‖ ≤ ‖u‖ + ‖v‖`。兩點距離就是 `‖u − v‖`。（定義在第 87 章 `NormedSpace`。）
- **開球** `B(c, r)`：所有和中心 `c` 距離 **小於** `r` 的點 `{v : ‖v − c‖ < r}`；**閉球** `B̄(c, r)` 則是距離 **小於等於** `r` 的點。
- **Cauchy 數列**：越後面的項彼此越靠近的數列（任給 `ε > 0`，從某項之後任兩項距離都 `< ε`）。
- **完備**（complete）：每個 Cauchy 數列都真的收斂到空間裡的某一點。完備的賦範空間又叫 **Banach 空間**。實數 `ℝ` 是完備的；有理數 `ℚ` 不是（`1, 1.4, 1.41, 1.414, …` 是 Cauchy 但極限 `√2` 不在 `ℚ` 裡）。
- **閉集**：這裡用「序列閉」的版本——集合 `F` 裡任何收斂數列的極限仍然在 `F` 裡。

### 直覺：為什麼「蓋滿」就一定有一塊「胖」的？

把每個 `Fₙ` 想成一張「很薄」的網（不含任何球，叫做**無處稠密**的閉集）。Baire 定理說：可數多張薄網不可能把完備空間「鋪滿」。

例如在實數線上，單點集 `{q}` 是閉集也不含任何開區間。有理數只有可數多個，所以 `ℚ = ⋃ {qₙ}`；但 `ℝ` 不是可數多個單點的聯集——這正好呼應 Baire 定理（`ℝ` 是不可數的，這也可以從 Baire 推出來）。

### 紙筆證明（反證法 + 套疊球）

假設每個 `Fₙ` 都不含球。

1. 從一顆球 `B₀ = B̄(0, 1)` 開始。
2. 因為 `F₀` 不含球，`B₀` 裡面一定有點不在 `F₀`；又因為 `F₀` 是閉的，那個點附近一小塊都不在 `F₀`。於是可以在 `B₀` 裡挑一顆更小的閉球 `B₁`（半徑至多是原本的一半）完全避開 `F₀`。
3. 同理在 `B₁` 裡挑 `B₂` 避開 `F₁`，在 `B₂` 裡挑 `B₃` 避開 `F₂`……得到一串**套疊**（一個包一個）的球，半徑 `rₖ ≤ 1/2ᵏ → 0`。
4. 球心 `c₀, c₁, c₂, …` 是 Cauchy 數列（因為後面的球心都落在前面的球裡，而球越縮越小）。由**完備性**，它收斂到某個點 `L`。
5. `L` 落在每一顆閉球 `B_{n+1}` 裡，因此 `L ∉ Fₙ` 對所有 `n` 成立——但 `⋃ Fₙ` 是整個空間，矛盾。

完備性只在第 4 步用到，但少了它整個論證就垮了（在 `ℚ` 上，極限可能「掉出去」）。

## 定義與符號

本章沿用第 87 章的 `NormedVS`（賦範向量空間型別類別），向量運算寫成 `add`、`sub`、`smul`，範數寫成 `norm`。另外要注意：本函式庫的 `a < b` 定義為 `a ≤ b ∧ a ≠ b`（見 `Order.lean`），所以證明中常看到 `hε.2` 取出「`≠`」那一半。

### `SeqClosed`：序列閉

```lean
/-- 序列閉。 -/
def SeqClosed (F : V → Prop) : Prop := ∀ (u : Nat → V) (L : V), (∀ n, F (u n)) → Tendsto u L → F L
```

- 集合在本庫裡用「謂詞」`F : V → Prop` 表示：`F v` 成立就代表「`v ∈ F`」。
- `SeqClosed F`：對任何數列 `u`，如果每一項 `u n` 都在 `F` 裡、且 `u` 收斂到 `L`（`Tendsto u L`），那 `L` 也在 `F` 裡。

### `HasBall`：含一顆開球

```lean
/-- `F` 含一個開球。 -/
def HasBall (F : V → Prop) : Prop := ∃ c r, 0 < r ∧ ∀ v, norm (sub v c) < r → F v
```

存在中心 `c` 與正半徑 `r`，使開球 `B(c, r)` 整個落在 `F` 裡。

### `pow2R`：實數版的 `2ᵏ`

```lean
/-- `2ᵏ`。 -/
noncomputable def pow2R : Nat → Real
  | 0 => 1
  | k + 1 => (1 + 1) * pow2R k
```

用遞迴定義 `2⁰ = 1`、`2^{k+1} = 2·2ᵏ`，值是實數。`noncomputable` 的意思是「Lean 不會為它產生可執行程式碼」——因為本庫的實數本來就不能真的計算。

### `baireSeq`：套疊球的序列

```lean
/-- 套疊球的序列。 -/
noncomputable def baireSeq {F : Nat → V → Prop} (hF : ∀ n, SeqClosed (F n)) (hnb : ∀ n, ¬ HasBall (F n)) :
    Nat → V × Real
  | 0 => (zero, 1)
  | k + 1 =>
    if h : 0 < (baireSeq hF hnb k).2 then
      (Classical.choose (avoid_ball (hF k) (hnb k) (baireSeq hF hnb k).1 h),
       Classical.choose (Classical.choose_spec (avoid_ball (hF k) (hnb k) (baireSeq hF hnb k).1 h)))
    else baireSeq hF hnb k
```

- 回傳值是一對 `(球心, 半徑)`，型別 `V × Real`；`.1` 取球心，`.2` 取半徑。
- 第 0 顆球：中心是零向量、半徑 1。
- 第 `k+1` 顆：如果第 `k` 顆半徑是正的（事實上永遠是），就用 `avoid_ball` 這個「存在性」定理挑出新的中心與半徑。`Classical.choose` 是「從一個 `∃` 證明裡把見證拿出來」的工具（選擇公理）；`Classical.choose_spec` 則拿到那個見證滿足的性質。
- `else` 分支其實永遠不會被用到，只是為了讓定義在所有情況下都有值（Lean 要求函式是全的）。

## 招牌定理精講

### 定理：`Minilib.Functional.avoid_ball`

- **Lean 敘述**：

```lean
theorem avoid_ball {F : V → Prop} (hF : SeqClosed F) (hnb : ¬ HasBall F) (c : V) {r : Real} (hr : 0 < r) :
    ∃ c' r', 0 < r' ∧ r' + r' ≤ r ∧ norm (sub c' c) + norm (sub c' c) < r ∧ ∀ v, norm (sub v c') ≤ r' → ¬ F v := by
```

- **白話翻譯**：
  - `hF`：`F` 是閉集；`hnb`：`F` 不含任何開球。
  - `c`、`r > 0`：任意給一顆球 `B(c, r)`。
  - 結論：存在新中心 `c'` 與新半徑 `r' > 0`，滿足
    - `2r' ≤ r`（新半徑至多原來一半），
    - `2‖c' − c‖ < r`（新中心離舊中心不到 `r/2`），
    - 閉球 `B̄(c', r')` 裡沒有任何點屬於 `F`。
  - 一句話：**在任何球裡都能挑出一顆「至多一半大」、完全避開 `F` 的閉球。**

- **證明思路**：
  1. 球 `B(c, r/2)` 不可能整個落在 `F` 裡（否則 `F` 含球），所以有一點 `p`，`‖p − c‖ < r/2` 且 `p ∉ F`。
  2. 閉集的補集是開的（`open_compl`）：存在 `s > 0`，使 `B(p, s)` 完全不碰 `F`。
  3. 取 `r' = min(s/2, r/2)`、`c' = p`。那麼 `B̄(p, r') ⊆ B(p, s)` 避開 `F`，而且 `r' ≤ r/2`、`‖p − c‖ < r/2`。

- **Lean 證明逐段解說**：

先準備「`r/2`」這個數。本庫沒有除法記號，`r/2` 寫成 `r * inv (1 + 1)`：

```lean
  have h2 : (0 : Real) < 1 + 1 := by grind
  have hr2 : 0 < r * inv (1 + 1) := mul_pos hr (inv_pos h2)
  have e2 : r * inv (1 + 1) + r * inv (1 + 1) = r := by
    have := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
    rw [show r * inv (1 + 1) + r * inv (1 + 1) = r * ((1 + 1) * inv (1 + 1)) by grind, this, mul_one]
```

`e2` 證明 `r/2 + r/2 = r`：先用 `grind` 把左邊整理成 `r * (2 * inv 2)`，再用 `mul_inv_cancel`（`2 · 2⁻¹ = 1`）改寫。

接著是第 1 步：找出 `p`。

```lean
  have : ∃ p, norm (sub p c) < r * inv (1 + 1) ∧ ¬ F p := by
    rcases em (∃ p, norm (sub p c) < r * inv (1 + 1) ∧ ¬ F p) with h | h
    · exact h
    · exact absurd ⟨c, r * inv (1 + 1), hr2, fun v hv => by
        rcases em (F v) with h' | h'
        · exact h'
        · exact absurd ⟨v, hv, h'⟩ h⟩ hnb
```

這是古典邏輯的反證：`em` 是排中律（law of excluded middle，`P ∨ ¬P`）。如果找不到這樣的 `p`，那麼 `B(c, r/2)` 裡每個點都在 `F` 裡，就湊出 `HasBall F` 的證明 `⟨c, r/2, hr2, …⟩`，和 `hnb` 矛盾（`absurd`）。

第 2 步，套用 `open_compl` 拿到 `s`；第 3 步，用 `min` 定出 `r'`：

```lean
  obtain ⟨p, hp, hpF⟩ := this
  obtain ⟨s, hs, hsF⟩ := open_compl hF hpF
  -- …（省略：s/2 + s/2 = s 的計算）
  obtain ⟨r', hr'⟩ : ∃ r', r' = LinearOrderedField.min (s * inv (1 + 1)) (r * inv (1 + 1)) := ⟨_, rfl⟩
  have a1 : r' ≤ s * inv (1 + 1) := by rw [hr']; exact min_le_left _ _
  have a2 : r' ≤ r * inv (1 + 1) := by rw [hr']; exact min_le_right _ _
  have a0 : 0 < r' := by rw [hr']; exact lt_min hs2 hr2
  exact ⟨p, r', a0, by grind, by grind, fun v hv => hsF v (by grind)⟩
```

`obtain ⟨r', hr'⟩ : ∃ r', r' = … := ⟨_, rfl⟩` 是一個小技巧：替 `min(...)` 取一個名字 `r'`，同時保留等式 `hr'`。最後四個條件裡，三個線性不等式都交給 `grind` 處理（它知道 `a1`、`a2`、`e2`、`hp` 等假設）；最後一條用 `hsF`：若 `‖v − p‖ ≤ r' ≤ s/2 < s`，則 `v ∉ F`。

### 定理：`Minilib.Functional.baire`

- **Lean 敘述**：

```lean
theorem baire (hC : Complete V) {F : Nat → V → Prop} (hF : ∀ n, SeqClosed (F n)) (hcov : ∀ v, ∃ n, F n v) :
    ∃ n, HasBall (F n) := by
```

- **白話翻譯**：
  - `hC`：`V` 是完備的（Banach 空間）。
  - `F : Nat → V → Prop`：一列集合 `F 0, F 1, F 2, …`。
  - `hF`：每個 `F n` 都是閉集。
  - `hcov`：每個向量 `v` 都屬於某個 `F n`，也就是 `V = ⋃ₙ Fₙ`。
  - 結論：存在某個 `n`，`F n` 含一顆開球。

- **證明思路**：照「數學背景」中的五步。Lean 版本把套疊性質寫成一個漂亮的不等式 `‖c_{k+j} − c_k‖ + r_{k+j} ≤ r_k`（後面的球整個包在前面的球裡），再用 `r_k · 2ᵏ ≤ 1` 控制半徑。

- **Lean 證明逐段解說**：

**(1) 反證法開頭。**

```lean
  rcases em (∃ n, HasBall (F n)) with h | h
  · exact h
  exfalso
  have hnb : ∀ n, ¬ HasBall (F n) := fun n hn => h ⟨n, hn⟩
  let c : Nat → V := fun k => (baireSeq hF hnb k).1
  let r : Nat → Real := fun k => (baireSeq hF hnb k).2
```

若結論成立就直接結束；否則 `exfalso`（把目標換成 `False`，準備推出矛盾），並得到「每個 `Fₙ` 都不含球」的 `hnb`。用 `baireSeq` 造出球心序列 `c` 與半徑序列 `r`。

**(2) 半徑恆正 `hpos`**：對 `k` 做歸納。`k = 0` 時半徑是 1；`k+1` 時，因為 `r k > 0`，`baireSeq` 走 `if` 的真分支（`dite_eq_left ih` 把 `if h : … then … else …` 化成 then 分支），再從 `avoid_ball` 的性質拿到新半徑為正。

**(3) 每一步的三個性質 `step`**：`2r_{k+1} ≤ r_k`、`2‖c_{k+1} − c_k‖ < r_k`、`B̄(c_{k+1}, r_{k+1})` 避開 `F k`。這基本上就是把 `avoid_ball` 的結論「搬」過來，只是要先用 `show` 把 `c`、`r` 展開回 `baireSeq`，再 `rw [e]`。

**(4) 套疊不等式 `nest`。**

```lean
  have nest : ∀ k j, norm (sub (c (k + j)) (c k)) + r (k + j) ≤ r k := by
    intro k j; induction j with
    | zero => rw [Nat.add_zero, sub_self', norm_zero'']; grind
    | succ j ih =>
      obtain ⟨s1, s2, _⟩ := step (k + j)
      have t := norm_sub_le (c (k + j + 1)) (c (k + j)) (c k)
      have := norm_nonneg (sub (c (k + j + 1)) (c (k + j)))
      show norm (sub (c (k + j + 1)) (c k)) + r (k + j + 1) ≤ r k
      grind
```

對 `j` 歸納。`j = 0` 時左邊是 `‖0‖ + r_k = r_k`。歸納步：用三角不等式 `norm_sub_le` 得
`‖c_{k+j+1} − c_k‖ ≤ ‖c_{k+j+1} − c_{k+j}‖ + ‖c_{k+j} − c_k‖`，
再配合 `step` 給的 `‖c_{k+j+1} − c_{k+j}‖ + r_{k+j+1} ≤ r_{k+j}`（由 `2r' ≤ r`、`2‖c'−c‖ < r` 兩式相加除以 2 得到）以及歸納假設 `ih`，`grind` 一口氣完成線性推理。

**(5) 半徑衰減 `hr`**：`r_k · 2ᵏ ≤ 1`，同樣對 `k` 歸納，用 `2r_{k+1} ≤ r_k`。

**(6) 球心是 Cauchy 數列 `hcau`。**

```lean
  have hcau : Cauchy c := fun ε hε => by
    obtain ⟨K, hK⟩ := archimedean ((1 + 1) * inv ε)
    refine ⟨K, fun m n hm hn => ?_⟩
    obtain ⟨j1, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨j2, rfl⟩ := Nat.exists_eq_add_of_le hn
    have a := nest K j1; have b := nest K j2
    have t := norm_sub_le (c (K + j1)) (c K) (c (K + j2))
    -- …（省略：證明 2 r_K < ε）
    grind
```

- 用阿基米德性質（`archimedean`：任何實數都被某個自然數超過）取 `K > 2/ε`。
- `m, n ≥ K` 寫成 `m = K + j1`、`n = K + j2`（`Nat.exists_eq_add_of_le`，配合 `rfl` 直接把 `m` 代換掉）。
- 由 `nest`，`‖c_m − c_K‖ < r_K`、`‖c_n − c_K‖ < r_K`；三角不等式得 `‖c_m − c_n‖ < 2r_K`。
- 省略的部分證明 `2r_K < ε`：因為 `K ≤ 2^K`（`pow2R_ge`），`ε · 2^K > ε · K > 2`，又 `r_K · 2^K ≤ 1`，所以 `2r_K < ε`。這裡用 `le_total` 分情況、用 `<` 的定義（`≤ ∧ ≠`）逐一排除。

**(7) 收尾：取極限、推出矛盾。**

```lean
  obtain ⟨L, hL⟩ := hC c hcau
  obtain ⟨n, hn⟩ := hcov L
  obtain ⟨_, _, s3⟩ := step n
  refine s3 L ?_ hn
  have := norm_le_of_tendsto (x := c (n + 1)) (a := r (n + 1)) hL ⟨n + 1, fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have := nest (n + 1) j; have := hpos (n + 1 + j)
    rw [norm_sub_comm]; grind⟩
  rw [norm_sub_comm]; exact this
```

- 完備性 `hC` 給出極限 `L`。
- 覆蓋條件 `hcov` 說 `L` 在某個 `F n` 裡（`hn`）。
- `step n` 的第三部分 `s3` 說：若 `‖L − c_{n+1}‖ ≤ r_{n+1}` 則 `L ∉ F n`。`refine s3 L ?_ hn` 的意思是「把 `hn` 餵給 `s3 L _`，剩下的不等式留作新目標」，這樣只要證出不等式就得到 `False`。
- 不等式用第 94 章的 `norm_le_of_tendsto`：若對所有夠大的 `m`，`‖c_{n+1} − c_m‖ ≤ r_{n+1}`，且 `c_m → L`，則 `‖c_{n+1} − L‖ ≤ r_{n+1}`（「`≤` 在極限下保持」）。前提由 `nest (n+1) j` 提供。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `inv_succ_pos` | `1/(j+1) > 0` | `inv_pos` 加上 `natCast j ≥ 0` |
| `inv_succ_small` | 任給 `ε > 0`，`1/(j+1)` 最後會 `< ε` | 阿基米德性質取 `N > 1/ε`，再用 `le_total` 與 `<` 的定義分情況排除 |
| `open_compl` | 閉集補集是開的：`p ∉ F` ⇒ 有 `s > 0` 使 `B(p, s)` 不碰 `F` | 反證：若每個 `B(p, 1/(j+1))` 都碰到 `F`，用 `Classical.choose` 選出 `u j ∈ F` 收斂到 `p`，由序列閉得 `p ∈ F` |
| `pow2R_ge` | `k + 1 ≤ 2ᵏ` | 對 `k` 結構遞迴（定義中直接寫 `\| 0 => … \| k + 1 => …`），`grind` |

## 本章值得注意的 Lean 寫法

- **`rcases em P with h | h`**：排中律分兩種情況。本章大量用它做反證法——「如果結論成立就結束，否則……」。
- **`exfalso`**：把目標改成 `False`。之後只要湊出矛盾就好。
- **`Classical.choose` / `Classical.choose_spec`**：從 `h : ∃ x, P x` 拿出一個具體的 `x`（`Classical.choose h`）與它的性質（`Classical.choose_spec h : P (Classical.choose h)`）。`baireSeq` 與 `open_compl` 都用它把「每一步都存在」變成「一整個序列」。巢狀的 `∃ c' r', …` 要用兩層 `choose_spec` 才拿得到 `r'`。
- **`attribute [local instance] Classical.propDecidable`**：讓所有命題都可以當 `if` 的條件（古典邏輯下每個命題非真即假），`baireSeq` 中的 `if h : 0 < … then … else …` 需要它。
- **`dite_eq_left`**：`dite` 是「帶證明的 if」（dependent if-then-else）。已知條件成立時，`dite_eq_left h` 把整個 `if` 改寫成 then 分支。
- **`obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm`**：`hm : K ≤ m` 給出 `∃ j, m = K + j`；在模式中寫 `rfl` 會直接把 `m` 全部代換成 `K + j`。
- **`refine s3 L ?_ hn`**：`?_` 是「挖一個洞」，`refine` 會把洞變成新目標。
- **具名參數 `norm_le_of_tendsto (x := c (n + 1)) (a := r (n + 1))`**：手動指定隱式參數，幫 Lean 推斷型別。
- **`show …`**：把目標改寫成「定義上相等」的另一種樣子（例如把 `r (k+1)` 展開成 `(baireSeq hF hnb (k + 1)).2`），方便後面 `rw`。
- `grind`：本章所有線性不等式的苦工都交給它（見第 1 章）。

## 小結

本章用「套疊閉球 + 完備性」證明了 Baire 範疇定理 `baire`：完備賦範空間不能寫成可數多個不含球的閉集的聯集。關鍵引理 `avoid_ball` 負責每一步「縮小並避開」，`nest` 不等式把套疊結構濃縮成一行。下一章 `UniformBound`（第 96 章）直接 `import Minilib.Baire`，用它證明一致有界原理（Banach–Steinhaus 定理），之後的開映射定理（第 97 章）也建立在這條路線上。
