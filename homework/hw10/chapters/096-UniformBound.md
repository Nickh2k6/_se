# 第 96 章　UniformBound：一致有界原理（Banach–Steinhaus 定理）

> 原始檔：`Minilib/UniformBound.lean`（約 119 行）　依賴：`Baire`（第 95 章）　新增公理：無（本層零公理，但用到「完備」這個前提）

## 本章重點

這一章證明泛函分析的第一個大定理：**一致有界原理**（uniform boundedness principle，又叫 Banach–Steinhaus 定理）。白話說：

> 若 `V` 完備，`(Tᵢ)` 是一族（可以有無限多個、甚至不可數個）有界線性算子，而且**對每一個固定的向量 `v`**，數值 `‖Tᵢ v‖` 對所有 `i` 都有上界，那麼存在**一個共同的常數 `K`**，使得對所有 `i` 與所有 `v` 都有 `‖Tᵢ v‖ ≤ K‖v‖`。

也就是「逐點有界 ⇒ 一致有界」。招牌定理是 `uniform_boundedness`，輔助引理 `level_closed` 證明「水平集」是閉集。證明的核心是直接套用上一章的 Baire 範疇定理。下一章（第 97 章 `OpenMapping`）會 import 本章。

## 數學背景

### 名詞

- **線性算子**（linear operator）`T : V → W`：滿足 `T(u + v) = Tu + Tv`、`T(cv) = c·Tv` 的函式，就是線性代數裡的「線性變換」，只是空間可能是無限維。
- **有界線性算子**：存在常數 `C`，`‖Tv‖ ≤ C‖v‖` 對所有 `v` 成立。直覺上，`T` 不會把向量「拉長」超過 `C` 倍。（在第 87 章 `NormedSpace` 定義為 `BoundedLinear T C`。）
- **逐點有界**（pointwise bounded）：每個 `v` 各自有一個上界 `M_v`，`‖Tᵢ v‖ ≤ M_v` 對所有 `i`。不同的 `v` 上界可以不同。
- **一致有界**（uniformly bounded）：有一個與 `i` 無關的 `K`，`‖Tᵢ v‖ ≤ K‖v‖`。

### 為什麼這個定理令人驚訝？

每個 `Tᵢ` 自己的界 `Cᵢ` 可能對 `i` 越來越大，而逐點有界只是「一個 `v` 一個 `v` 地看」都不會爆掉。直覺上這好像不足以保證有一個統一的界——在不完備的空間裡確實可能失敗。完備性透過 Baire 定理把「每點都不爆」升級成「整體都不爆」。

### 紙筆證明

1. 定義水平集 `Fₙ = {v : 對所有 i，‖Tᵢ v‖ ≤ n}`。
2. 每個 `Fₙ` 是閉集（因為每個 `Tᵢ` 連續，`‖Tᵢ v‖ ≤ n` 這個條件在取極限時保持）。
3. 由逐點有界，每個 `v` 都在某個 `Fₙ` 裡（取 `n > M_v`），所以 `V = ⋃ Fₙ`。
4. 由 Baire 定理（第 95 章），某個 `F_N` 含一顆開球 `B(c, r)`。
5. 若 `‖u‖ < r`，則 `c + u` 與 `c` 都在球裡，所以
   `‖Tᵢ u‖ = ‖Tᵢ(c + u) − Tᵢ c‖ ≤ ‖Tᵢ(c + u)‖ + ‖Tᵢ c‖ ≤ N + N = 2N`。
6. **伸縮**（scaling）：任意 `v` 都可以縮成長度小於 `r` 的向量 `sv`，用第 5 步再放大回來，得到 `‖Tᵢ v‖ ≤ (4N/r)‖v‖`。所以 `K = 4N/r`。

## 定義與符號

本章沒有新的 `def`，沿用：

- 第 87 章的 `BoundedLinear T C`（結構，欄位 `map_add`、`map_smul`、`bound : ∀ u, norm (T u) ≤ C * norm u`），以及其推論 `BoundedLinear.lipschitz`：`‖Tu − Tv‖ ≤ C‖u − v‖`、`BoundedLinear.map_sub`：`T(u − v) = Tu − Tv`。
- 第 95 章的 `SeqClosed`、`HasBall`、`baire`。

一族算子在 Lean 裡寫成 `T : ι → V → W`：`ι`（讀作 iota）是任意的「索引型別」，`T i` 是第 `i` 個算子。`C : ι → Real` 是各自的界。

輔助小引理：

```lean
theorem add_sub_cancel'' (c u : V) : sub (add c u) c = u := by
  unfold sub; rw [NormedVS.add_comm c u, NormedVS.add_assoc, NormedVS.add_neg, NormedVS.add_zero]
```

`(c + u) − c = u`，用 `unfold sub` 展開減法定義再用加法公理改寫。

## 招牌定理精講

### 定理：`Minilib.Functional.level_closed`

- **Lean 敘述**：

```lean
theorem level_closed {ι : Type} {T : ι → V → W} {C : ι → Real} (hT : ∀ i, BoundedLinear (T i) (C i)) (b : Real) :
    SeqClosed (fun v => ∀ i, norm (T i v) ≤ b) := fun u L hu hL i => by
```

- **白話翻譯**：每個 `T i` 都是有界線性算子（界為 `C i`），`b` 是任意實數。則集合 `{v : 對所有 i，‖Tᵢ v‖ ≤ b}` 是（序列）閉集。

- **證明思路**：取數列 `uₙ → L`，每項都滿足 `‖Tᵢ uₙ‖ ≤ b`。要證 `‖Tᵢ L‖ ≤ b`。反證：若 `‖Tᵢ L‖ > b`，令差距 `g = ‖Tᵢ L‖ − b > 0`。取 `N` 使 `‖u_N − L‖ < g/(|Cᵢ| + 1)`。則
  `‖Tᵢ L‖ ≤ ‖Tᵢ L − Tᵢ u_N‖ + ‖Tᵢ u_N‖ ≤ Cᵢ‖L − u_N‖ + b ≤ |Cᵢ|·‖u_N − L‖ + b < g + b = ‖Tᵢ L‖`，矛盾。
  （用 `|Cᵢ| + 1` 而不是 `Cᵢ`，是因為 `Cᵢ` 可能是 0 或負數，不能拿來當分母。）

- **Lean 證明逐段解說**：

```lean
  refine le_of_not_lt fun hlt => ?_
  have hc : 0 < LinearOrderedField.abs (C i) + 1 := by have := LinearOrderedField.abs_nonneg (C i); grind
  obtain ⟨N, hN⟩ := hL ((norm (T i L) - b) * inv (LinearOrderedField.abs (C i) + 1)) (mul_pos (by grind) (inv_pos hc))
  have h1 := hN N (Nat.le_refl N)
```

- `le_of_not_lt`：要證 `x ≤ b`，改證「`b < x` 會導致矛盾」。`hlt : b < ‖Tᵢ L‖`。
- 把 `ε = g/(|Cᵢ|+1)` 餵給收斂定義 `hL`，拿到 `N`，`h1 : ‖u_N − L‖ < ε`。

```lean
  have hlip := (hT i).lipschitz L (u N)
  rw [norm_sub_comm L (u N)] at hlip
  have t := norm_sub_le (T i L) (T i (u N)) zero
  -- …（省略：把 sub w zero 化成 w）
  have hb := hu N i
```

- `hlip`：`‖Tᵢ L − Tᵢ u_N‖ ≤ Cᵢ‖u_N − L‖`。
- `t`：三角不等式（以零向量當中間點，化簡後就是 `‖Tᵢ L‖ ≤ ‖Tᵢ L − Tᵢ u_N‖ + ‖Tᵢ u_N‖`）。
- `hb`：`‖Tᵢ u_N‖ ≤ b`。

剩下的 `m1`、`m2`、`m3` 把 `(|Cᵢ|+1)·ε = g` 算出來（利用 `mul_inv_cancel`），並用 `le_abs_self`（`Cᵢ ≤ |Cᵢ|`）得 `Cᵢ‖…‖ ≤ |Cᵢ|‖…‖`，最後 `grind` 把所有線性不等式串起來得到矛盾。

### 定理：`Minilib.Functional.uniform_boundedness`

- **Lean 敘述**：

```lean
theorem uniform_boundedness (hC : Complete V) {ι : Type} {T : ι → V → W} {C : ι → Real}
    (hT : ∀ i, BoundedLinear (T i) (C i)) (hpt : ∀ v, ∃ M, ∀ i, norm (T i v) ≤ M) :
    ∃ K, ∀ i v, norm (T i v) ≤ K * norm v := by
```

- **白話翻譯**：
  - `hC`：`V` 完備。
  - `hT`：每個 `T i` 都是有界線性算子。
  - `hpt`：逐點有界——對每個 `v`，有一個 `M`（依賴 `v`）使所有 `‖Tᵢ v‖ ≤ M`。
  - 結論：存在一個 `K`，對所有 `i`、所有 `v`，`‖Tᵢ v‖ ≤ K‖v‖`。

- **證明思路**：照「數學背景」六步。伸縮那一步要小心 `v = 0` 以及「嚴格／非嚴格不等式」，所以 Lean 版本用反證法加一個小餘量 `δ`：
  假設 `‖Tᵢ v‖ > (4N/r)‖v‖`，令差距 `D > 0`；取很小的 `δ = D·r/(4N+1)`，再取縮放倍率 `s = r / (2(‖v‖ + δ))`（分母一定為正，`v = 0` 也沒問題）。則 `‖sv‖ < r`，所以 `s‖Tᵢ v‖ ≤ 2N`，即
  `‖Tᵢ v‖ ≤ 2N · 2(‖v‖ + δ)/r = (4N/r)‖v‖ + 4Nδ/r < (4N/r)‖v‖ + D = ‖Tᵢ v‖`，矛盾。

- **Lean 證明逐段解說**：

**(1) 套用 Baire。**

```lean
  obtain ⟨N, c, r, hr, hball⟩ := baire hC (F := fun n v => ∀ i, norm (T i v) ≤ natCast n)
    (fun n => level_closed hT _) (fun v => by
      obtain ⟨M, hM⟩ := hpt v
      obtain ⟨n, hn⟩ := archimedean M
      exact ⟨n, fun i => le_trans _ _ _ (hM i) (le_of_lt hn)⟩)
```

- `(F := …)` 指定 Baire 定理中的集合族為 `Fₙ = {v : ∀ i, ‖Tᵢ v‖ ≤ n}`。
- 閉集條件由 `level_closed` 提供。
- 覆蓋條件：給 `v`，由 `hpt` 拿到 `M`，再用阿基米德性質取自然數 `n > M`，於是 `v ∈ Fₙ`。
- 結論拆成：`N`（哪一個集合）、`c`（球心）、`r`（半徑）、`hr : 0 < r`、`hball`（球內的點都在 `F_N`）。

**(2) 小向量的界 `small`。**

```lean
  have small : ∀ i u, norm u < r → norm (T i u) ≤ natCast N + natCast N := fun i u hu => by
    have a := hball (add c u) (by rw [add_sub_cancel'']; exact hu) i
    have b := hball c (by rw [sub_self', norm_zero'']; exact hr) i
    have e : T i u = sub (T i (add c u)) (T i c) := by rw [← (hT i).map_sub, add_sub_cancel'']
    rw [e]
    -- …（省略：三角不等式 ‖x − y‖ ≤ ‖x‖ + ‖y‖）
    grind
```

- `a`：`c + u` 在球裡（因為 `‖(c+u) − c‖ = ‖u‖ < r`），所以 `‖Tᵢ(c+u)‖ ≤ N`。
- `b`：`c` 本身在球裡（距離 0 < r），所以 `‖Tᵢ c‖ ≤ N`。
- `e`：由線性，`Tᵢ u = Tᵢ(c+u) − Tᵢ c`。
- 三角不等式 + `grind` 得 `‖Tᵢ u‖ ≤ 2N`。

**(3) 提出 `K = 4N/r` 並開始反證。**

```lean
  refine ⟨(1 + 1 + 1 + 1) * natCast N * inv r, fun i v => ?_⟩
  refine le_of_not_lt fun hlt => ?_
  -- …
  obtain ⟨D, hD, hDdef⟩ : ∃ D, 0 < D ∧ D = norm (T i v) - (1 + 1 + 1 + 1) * natCast N * inv r * norm v :=
    ⟨_, by grind, rfl⟩
  have hq : 0 < (1 + 1 + 1 + 1) * natCast N + 1 := by grind
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ, 0 < δ ∧ δ = D * r * inv ((1 + 1 + 1 + 1) * natCast N + 1) :=
    ⟨_, mul_pos (mul_pos hD hr) (inv_pos hq), rfl⟩
  have hw : 0 < (1 + 1) * (norm v + δ) := by grind
  obtain ⟨s, hs, hsd⟩ : ∃ s, 0 < s ∧ s = r * inv ((1 + 1) * (norm v + δ)) := ⟨_, mul_pos hr (inv_pos hw), rfl⟩
```

本庫沒有數字字面值 `4`，寫成 `1 + 1 + 1 + 1`。用 `obtain ⟨x, hx, hxdef⟩ : ∃ x, 0 < x ∧ x = … := ⟨_, …, rfl⟩` 的手法依序替 `D`、`δ`、`s` 取名，同時記下它們為正與它們的定義式。

**(4) 縮小後套用 `small`，再放大回去。**

```lean
  have hsv : norm (smul s v) < r := by
    -- …（‖sv‖ = s‖v‖ < s·2(‖v‖+δ) = r）
  have hsm := small i (smul s v) hsv
  rw [(hT i).map_smul, norm_smul, abs_of_nonneg (le_of_lt hs)] at hsm
```

`hsm` 原本是 `‖Tᵢ(sv)‖ ≤ 2N`，用線性 `map_smul` 和 `norm_smul`（`‖sw‖ = |s|‖w‖`）化成 `s‖Tᵢ v‖ ≤ 2N`。接著 `m1`、`m2` 兩邊乘 `2(‖v‖+δ)` 再乘 `r⁻¹`，得到 `‖Tᵢ v‖ ≤ 2N · 2(‖v‖+δ) · r⁻¹`。

**(5) 餘量夠小，推出矛盾。**

```lean
  have hbound : (1 + 1 + 1 + 1) * natCast N * inv r * δ < D := by
    -- …（4N·δ/r = D · 4N/(4N+1) < D）
  have : (natCast N + natCast N) * ((1 + 1) * (norm v + δ)) * inv r
      = (1 + 1 + 1 + 1) * natCast N * inv r * norm v + (1 + 1 + 1 + 1) * natCast N * inv r * δ := by grind
  grind
```

`hbound`：代入 `δ` 的定義，`4Nδ/r = D · (4N/(4N+1)) < D`。最後的等式把上界展開成 `(4N/r)‖v‖ + 4Nδ/r`，`grind` 結合 `hDdef`（`D = ‖Tᵢ v‖ − (4N/r)‖v‖`）得到 `‖Tᵢ v‖ < ‖Tᵢ v‖`，矛盾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `add_sub_cancel''` | `(c + u) − c = u` | 展開 `sub`，用交換律、結合律、`add_neg`、`add_zero` 改寫 |
| `level_closed` | 水平集 `{v : ∀ i, ‖Tᵢ v‖ ≤ b}` 是閉集 | 見上方精講：反證 + Lipschitz 估計 |
| `uniform_boundedness` | 逐點有界 ⇒ 一致有界 | 見上方精講：Baire + 伸縮 |

## 本章值得注意的 Lean 寫法

- **索引族 `{ι : Type} {T : ι → V → W}`**：`ι` 可以是任何型別（`Nat`、`Real`、甚至更大的型別），所以本定理對「任意多個」算子都成立，不限於可數。
- **`baire hC (F := …)`**：用具名參數指定隱式參數 `F`，否則 Lean 無法從目標猜出要哪一族集合。
- **`obtain ⟨N, c, r, hr, hball⟩ := …`**：一次把巢狀的 `∃ n, ∃ c r, 0 < r ∧ …` 全部拆開（`HasBall` 是 `def`，`obtain` 會自動展開）。
- **`le_of_not_lt fun hlt => ?_`**：本章兩個定理都用「證 `≤` 改成否定 `>`」的反證模式。
- **`obtain ⟨x, hx, hxdef⟩ : ∃ x, P x ∧ x = expr := ⟨_, proof, rfl⟩`**：替一個長算式取名並保留定義等式。這比 `let` 好用，因為之後 `grind` 可以直接看到 `hxdef` 這條等式。
- **`rw [show A = B by grind, ...]`**：先用 `grind` 證明一個代數恆等式，再拿它來改寫。本章大量用於「把 `x * inv x` 湊在一起」，再用 `mul_inv_cancel` 消成 1。
- **常數寫成 `1 + 1 + 1 + 1`**：本庫的 `Real` 沒有數字字面值 `4`，一律用 1 相加表示。

## 小結

本章用第 95 章的 Baire 範疇定理，證明了一致有界原理 `uniform_boundedness`：完備空間上，一族逐點有界的有界線性算子必然一致有界，而且常數可以取 `4N/r`。技術上的兩個重點是水平集為閉集（`level_closed`），以及用「反證 + 小餘量 `δ`」處理伸縮。下一章第 97 章 `OpenMapping` 會 import 本章（並沿用 `add_sub_cancel''` 等工具）來證明開映射定理。
