# 第 86 章　UrysohnMetric：度量空間的 Urysohn 引理

> 原始檔：`Minilib/UrysohnMetric.lean`（約 192 行）　依賴：`MetricCompact`（第 85 章；間接用到第 12 章 `Real` 的完備性公理與阿基米德性質）　新增公理：無

## 本章重點

本章證明**度量空間的 Urysohn 引理**（`urysohn`）：在度量空間中，任給兩個**不相交、非空的閉集** `A`、`B`，都存在一個**連續函數** `f : X → [0, 1]`，在 `A` 上恆等於 `0`、在 `B` 上恆等於 `1`。直覺上，這個 `f` 是一個「從 `A` 平滑過渡到 `B` 的坡道」。

構造方式非常具體：

```
f(x) = d(x, A) / ( d(x, A) + d(x, B) )
```

其中 `d(x, A)` 是「點到集合的距離」。為此本章先定義 `distSet`（點到集合的距離），證明它非負、**1-Lipschitz**（`distSet_lip`），以及「在閉集上距離為 0 ⟺ 點屬於集合」（`mem_of_distSet_zero`）。最後用一個純代數的商估計 `quot_bound` 處理連續性。

## 數學背景

### 點到集合的距離

給定度量空間中的非空集合 `A` 與點 `x`，定義

```
d(x, A) = inf { d(x, a) : a ∈ A }
```

**下確界**（infimum，簡寫 inf）是「最大的下界」：所有 `d(x, a)` 都 `≥ d(x, A)`，而且任何比它大的數都不再是下界。例如 `A = (0, 1]`、`x = 0` 時，`d(0, A) = 0`，雖然 `0 ∉ A`。

重要性質：
1. `d(x, A) ≥ 0`；`x ∈ A` 時 `d(x, A) = 0`。
2. **1-Lipschitz**：`d(x, A) ≤ d(x, y) + d(y, A)`，因此 `|d(x, A) − d(y, A)| ≤ d(x, y)`。這代表 `x ↦ d(x, A)` 是連續函數，而且變化量不超過點移動的距離。
3. 若 `A` 是**閉集**，則 `d(x, A) = 0` ⟹ `x ∈ A`。（上面的 `(0, 1]` 例子說明「閉」不能省。）

### 閉集與連續（序列版本）

本章的「閉集」用**序列**定義：`A` 是閉的，若 `A` 中任何收斂序列的極限仍在 `A` 中。在度量空間中這和「補集是開集」等價，但用序列定義在證明中比較好用。

「連續」用 ε-δ 定義：對每點 `x` 與每個 `ε > 0`，存在 `δ > 0`，使 `d(y, x) < δ` ⟹ `|f(y) − f(x)| < ε`。

### Urysohn 函數為什麼可行

`f(x) = d(x, A) / (d(x, A) + d(x, B))`：
- 分母永遠 `> 0`：若 `d(x, A) + d(x, B) = 0`，兩項都非負，所以都是 `0`，由性質 3 得 `x ∈ A` 且 `x ∈ B`，與不相交矛盾。
- `x ∈ A`：分子 `d(x, A) = 0`，`f(x) = 0`。
- `x ∈ B`：`d(x, B) = 0`，`f(x) = d(x, A)/d(x, A) = 1`。
- `0 ≤ f(x) ≤ 1`：分子非負，而且不超過分母。
- 連續：分子、分母都是 1-Lipschitz 函數，分母又不為零，所以商連續。Lean 版本要把這句話做成具體的 `δ`，於是有了 `quot_bound`。

## 定義與符號

### `ClosedM`、`ContM`

```lean
/-- 序列閉。 -/
def ClosedM (A : Set X) : Prop := ∀ (u : Nat → X) (L : X), (∀ n, u n ∈ A) → Conv u L → L ∈ A

/-- 連續（到 `ℝ`）。 -/
def ContM (f : X → Real) : Prop := ∀ x ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y, d y x < δ → abs (f y - f x) < ε
```

- `ClosedM A`：`A` 中的序列 `u` 若收斂到 `L`（`Conv` 見第 85 章），則 `L ∈ A`。
- `ContM f`：`f : X → Real` 在每一點 ε-δ 連續。`X` 上的距離是 `MetricSp` 的 `d`，`Real` 上用絕對值 `abs`。

### `distSet`：點到集合的距離

本庫的實數只有**上確界**（supremum，最小上界）的完備性公理 `completeness`（第 12 章），沒有直接的下確界。所以用一個小技巧：

```
inf { d(x, a) } = − sup { −d(x, a) }
```

```lean
theorem distSet_ex (A : Set X) (hA : ∃ a, a ∈ A) (x : X) :
    ∃ L, (∀ t ∈ (fun t => ∃ a, a ∈ A ∧ t = -d x a), t ≤ L) ∧ (∀ b, (∀ t ∈ (fun t => ∃ a, a ∈ A ∧ t = -d x a), t ≤ b) → L ≤ b) := by
  obtain ⟨a, ha⟩ := hA
  exact completeness _ ⟨_, a, ha, rfl⟩ ⟨0, fun t ⟨a, _, ht⟩ => by have := d_nonneg x a; grind⟩

/-- 到集合的距離。 -/
noncomputable def distSet (A : Set X) (hA : ∃ a, a ∈ A) (x : X) : Real := -Classical.choose (distSet_ex A hA x)
```

- `distSet_ex`：集合 `{ −d(x, a) : a ∈ A }` 有上確界 `L`。用 `completeness` 需要兩個條件：集合非空（因 `A` 非空）、有上界（每個 `−d(x, a) ≤ 0`，因為距離非負）。
- `distSet A hA x`：取出那個上確界（`Classical.choose`），再加負號。
- 注意 `distSet` 需要「`A` 非空」的證明 `hA` 當參數——空集合的下確界沒有意義。
- `noncomputable`：因為用了 `Classical.choose`，Lean 無法真的「算出」這個值，必須標註為不可計算。

## 招牌定理精講

### 定理：`Minilib.TopSp.MetricSp.distSet_lip`

- **Lean 敘述**：

```lean
/-- **1-Lipschitz**：`d(x, A) ≤ d(x, y) + d(y, A)`。 -/
theorem distSet_lip {A : Set X} (hA : ∃ a, a ∈ A) (x y : X) : distSet A hA x ≤ d x y + distSet A hA y := by
```

- **白話翻譯**：對非空集合 `A` 與任兩點 `x, y`，`x` 到 `A` 的距離不超過「`x` 到 `y` 的距離」加上「`y` 到 `A` 的距離」。
- **證明思路**：反證。若 `d(x, A) > d(x, y) + d(y, A)`，令差距為 `ε > 0`。由下確界的性質（`distSet_approx`），存在 `a ∈ A` 使 `d(y, a) < d(y, A) + ε`。那麼 `d(x, A) ≤ d(x, a) ≤ d(x, y) + d(y, a) < d(x, y) + d(y, A) + ε = d(x, A)`，矛盾。
- **Lean 證明逐段解說**：

```lean
  refine le_of_not_lt fun hlt => ?_
  obtain ⟨a, ha, hd⟩ := distSet_approx hA y (ε := distSet A hA x - (d x y + distSet A hA y)) (by grind)
  have := distSet_le hA x ha; have := d_tri x y a; grind
```

- `le_of_not_lt`：要證 `p ≤ q`，只要證「`q < p` 不成立」，`hlt` 就是那個要推翻的假設。
- `distSet_approx`：下確界可以被逼近——對任何 `ε > 0` 都找得到 `a ∈ A` 使 `d(y, a) < d(y, A) + ε`。這裡把 `ε` 指定為差距 `d(x, A) − (d(x, y) + d(y, A))`，`by grind` 由 `hlt` 證它是正的。
- `distSet_le`：`d(x, A) ≤ d(x, a)`（下確界是下界）；`d_tri`：三角不等式。最後 `grind` 把三個不等式串起來得到矛盾。

---

### 定理：`Minilib.TopSp.MetricSp.mem_of_distSet_zero`

- **Lean 敘述**：

```lean
/-- 閉集上 `d(x, A) = 0` ⇒ `x ∈ A`。 -/
theorem mem_of_distSet_zero {A : Set X} (hA : ∃ a, a ∈ A) (hcl : ClosedM A) {x : X} (h : distSet A hA x = 0) : x ∈ A := by
```

- **白話翻譯**：`A` 非空且（序列）閉，若 `x` 到 `A` 的距離是 `0`，則 `x ∈ A`。
- **證明思路**：因為 `d(x, A) = 0`，對每個 `n` 都能在 `A` 中找 `u_n` 使 `d(x, u_n) < 1/(n+1)`。於是 `u_n → x`；`A` 閉，所以 `x ∈ A`。證 `u_n → x` 時，給定 `ε`，用阿基米德性質找 `N > 1/ε`，則 `n ≥ N` 時 `1/(n+1) < ε`。
- **Lean 證明逐段解說**：

**第一段：造出逼近序列 `u`。**

```lean
  have hpos : ∀ n : Nat, (0 : Real) < inv (natCast n + 1) := fun n => inv_pos (by have := natCast_nonneg n; grind)
  obtain ⟨u, hu'⟩ : ∃ u : Nat → X, ∀ n, u n ∈ A ∧ d x (u n) < distSet A hA x + inv (natCast n + 1) :=
    ⟨fun n => Classical.choose (distSet_approx hA x (hpos n)), fun n => Classical.choose_spec (distSet_approx hA x (hpos n))⟩
  have hu : ∀ n, u n ∈ A ∧ d x (u n) < inv (natCast n + 1) := fun n => by have := hu' n; rw [h] at this; grind
```

- `natCast n` 是自然數 `n` 轉成實數；`inv (natCast n + 1)` 就是 `1/(n+1)`，`hpos` 證它為正。
- 對每個 `n` 用 `distSet_approx`（取 `ε = 1/(n+1)`）選一個點，`Classical.choose` 把這些選擇組成序列 `u`。
- `hu`：把 `d(x, A) = 0`（`h`）代入，得 `d(x, u n) < 1/(n+1)`。

**第二段：套用閉集定義，轉成證明收斂。**

```lean
  refine hcl u x (fun n => (hu n).1) (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [d_comm]
```

`hcl` 需要「`u` 在 `A` 中」與「`u → x`」，前者已有，後者展開 `Conv` 得到：對 `ε > 0` 找 `N`。`archimedean`（第 12 章）給出自然數 `N > 1/ε`。`d_comm` 把 `d (u n) x` 翻成 `d x (u n)`，對上 `hu` 的形狀。

**第三段：證明 `1/(n+1) < ε`。**

```lean
  have hq : (0 : Real) < natCast n + 1 := by have := natCast_nonneg n; grind
  have i1 := mul_inv_cancel _ (fun e => hq.2 e.symm)
  have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hnn := natCast_le_natCast hn
  have m := mul_lt_mul_left (show inv ε < natCast n + 1 by grind) hε
  rw [ie] at m
  have : inv (natCast n + 1) < ε := by
    rcases le_total ε (inv (natCast n + 1)) with h' | h'
    · exfalso; have := mul_le_mul_right h' (le_of_lt hq); rw [CommRing.mul_comm (inv _), i1] at this; grind
    · rcases em (inv (natCast n + 1) = ε) with e | e
      · exfalso; rw [← e, CommRing.mul_comm, i1] at m; grind
      · exact ⟨h', e⟩
  exact lt_trans (hu n).2 this
```

這段是純粹的實數不等式操作（本庫沒有除法專用的引理，只好手動做）：

- 由 `N ≤ n` 得 `1/ε < N ≤ n < n + 1`，兩邊乘 `ε` 得 `1 < ε(n+1)`（`m`）。
- 用 `le_total`（任兩數可比較）分情況：
  - 若 `ε ≤ 1/(n+1)`：兩邊乘 `n+1` 得 `ε(n+1) ≤ 1`，與 `m` 矛盾。
  - 否則 `1/(n+1) ≤ ε`；再用 `em`（排中律）看兩者是否相等：相等則 `m` 變成 `1 < 1`，矛盾；不相等就得到嚴格的 `<`（記得本庫 `a < b` 定義為 `a ≤ b ∧ a ≠ b`，所以用 `⟨h', e⟩` 組出來）。
- 最後 `d(x, u n) < 1/(n+1) < ε`，用 `lt_trans` 串起來。

---

### 定理：`Minilib.TopSp.MetricSp.urysohn`

- **Lean 敘述**：

```lean
/-- **Urysohn 引理**（度量空間）。 -/
theorem urysohn {A B : Set X} (hA : ∃ a, a ∈ A) (hB : ∃ b, b ∈ B) (hAc : ClosedM A) (hBc : ClosedM B)
    (hdisj : ∀ x, x ∈ A → x ∈ B → False) :
    ∃ f : X → Real, ContM f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, x ∈ A → f x = 0) ∧ (∀ x, x ∈ B → f x = 1) := by
```

- **白話翻譯**：
  - `hA`、`hB`：`A`、`B` 非空；`hAc`、`hBc`：兩者都是閉集；`hdisj`：兩者不相交。
  - 結論：存在 `f : X → ℝ`，它連續、值域在 `[0, 1]`、在 `A` 上為 `0`、在 `B` 上為 `1`。
- **證明思路**：取 `f(x) = d(x, A)/(d(x, A) + d(x, B))`，依序驗證四個性質（見「數學背景」）。
- **Lean 證明逐段解說**：

**第一段：兩個輔助事實。**

```lean
  have hD : ∀ x, 0 < distSet A hA x + distSet B hB x := fun x => by
    have a0 := distSet_nonneg hA x; have b0 := distSet_nonneg hB x
    rcases em (distSet A hA x + distSet B hB x = 0) with z | z
    · exfalso
      exact hdisj x (mem_of_distSet_zero hA hAc (by grind)) (mem_of_distSet_zero hB hBc (by grind))
    · exact ⟨by grind, fun e => z e.symm⟩
  have z0 : ∀ {C : Set X} (hC : ∃ c, c ∈ C) x, x ∈ C → distSet C hC x = 0 := fun hC x hx => by
    have := distSet_le hC x hx; rw [d_self] at this; have := distSet_nonneg hC x; grind
```

- `hD`：分母恆正。若分母為 `0`，兩個非負數的和為 `0`，`grind` 推出各自為 `0`，再用 `mem_of_distSet_zero` 得 `x ∈ A`、`x ∈ B`，與 `hdisj` 矛盾。
- `z0`：集合中的點到該集合的距離為 `0`（`0 ≤ d(x, C) ≤ d(x, x) = 0`）。

**第二段：給出 `f`，拆成四個子目標。**

```lean
  refine ⟨fun x => distSet A hA x * inv (distSet A hA x + distSet B hB x), fun x ε hε => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
```

`f x = d(x, A) * (d(x, A) + d(x, B))⁻¹`。四個 `?_` 依序是：連續、值域、在 `A` 上為 0、在 `B` 上為 1。

**第三段：連續性（最長的部分）。** 固定 `x`，令 `Q = d(x, A) + d(x, B) > 0`，取

```
δ = min( Q/4 , εQ/6 )
```

```lean
    obtain ⟨Q, hQd⟩ : ∃ Q, Q = distSet A hA x + distSet B hB x := ⟨_, rfl⟩
    have hQ : 0 < Q := by rw [hQd]; exact hD x
    have h6 : (0 : Real) < 1 + 1 + 1 + 1 + 1 + 1 := by grind
    refine ⟨LinearOrderedField.min (Q * inv (1 + 1 + 1 + 1)) (ε * Q * inv (1 + 1 + 1 + 1 + 1 + 1)),
      lt_min (mul_pos hQ (inv_pos (by grind))) (mul_pos (mul_pos hε hQ) (inv_pos h6)), fun y hy => ?_⟩
    -- …（省略：準備 d(y,x) < Q/4、d(y,x) < εQ/6、兩個 distSet 的 Lipschitz 估計、以及 2⁻¹、4⁻¹、6⁻¹ 的代數事實）
    show abs (distSet A hA y * inv (distSet A hA y + distSet B hB y) - distSet A hA x * inv (distSet A hA x + distSet B hB x)) < ε
    rw [← hQd]
    refine quot_bound (t := d y x) hQ ?_ ?_ ?_
```

關鍵是把目標交給代數引理 `quot_bound`：

```lean
/-- 商的估計：`Q/2 ≤ P`、`|aQ − bP| ≤ 3tQ`、`6t < εQ` ⇒ `|a/P − b/Q| < ε`。 -/
theorem quot_bound {a b P Q t ε : Real} (hQ : 0 < Q) (hP : Q * inv (1 + 1) ≤ P) (hnum : abs (a * Q - b * P) ≤ (1 + 1 + 1) * t * Q)
    (ht : (1 + 1 + 1 + 1 + 1 + 1) * t < ε * Q) : abs (a * inv P - b * inv Q) < ε := by
```

它的紙筆證明是 `|a/P − b/Q| = |aQ − bP| / (PQ) ≤ 3tQ/(PQ) = 3t/P ≤ 6t/Q < ε`（中間用 `P ≥ Q/2` 得 `1/P ≤ 2/Q`）。這裡 `a = d(y, A)`、`P = d(y, A) + d(y, B)`、`b = d(x, A)`、`t = d(y, x)`。三個子目標：

1. **`Q/2 ≤ P`**：由 Lipschitz，`|P − Q| ≤ 2 d(y, x) < 2 · Q/4 = Q/2`。交給 `grind [LinearOrderedField.abs]`。
2. **`|aQ − bP| ≤ 3tQ`**：先用代數恆等式改寫

   ```
   aQ − bP = (d(y,A) − d(x,A))·Q − d(x,A)·((d(y,A) − d(x,A)) + (d(y,B) − d(x,B)))
   ```

   再用三角不等式 `abs_triangle`、`|xy| = |x||y|`（`abs_mul`）估計：第一項 `≤ t·Q`，第二項 `≤ d(x,A)·2t ≤ Q·2t`，合計 `≤ 3tQ`。

   ```lean
      have t1 := abs_triangle ((distSet A hA y - distSet A hA x) * (distSet A hA x + distSet B hB x))
        (-(distSet A hA x * ((distSet A hA y - distSet A hA x) + (distSet B hB y - distSet B hB x))))
      rw [abs_neg, LinearOrderedField.abs_mul, LinearOrderedField.abs_mul, abs_of_nonneg (le_of_lt (hD x)), abs_of_nonneg a0] at t1
      -- …（省略：t2 再用一次三角不等式；m1、m2、m3 把各項乘上非負數）
      grind
   ```

3. **`6t < εQ`**：由 `d(y, x) < εQ/6` 兩邊乘 6。

**第四段：值域 `[0, 1]`。**

```lean
  · have := hD x; have a0 := distSet_nonneg hA x; have b0 := distSet_nonneg hB x
    have iD := mul_inv_cancel _ (fun e => (hD x).2 e.symm)
    refine ⟨mul_nonneg a0 (le_of_lt (inv_pos (hD x))), ?_⟩
    have := mul_le_mul_right (show distSet A hA x ≤ distSet A hA x + distSet B hB x by grind) (le_of_lt (inv_pos (hD x)))
    rw [iD] at this; exact this
```

非負：非負數乘正數的倒數。`≤ 1`：分子 `≤` 分母，兩邊乘分母的倒數，右邊變成 `1`（`iD`）。

**第五段：在 `A`、`B` 上的值。**

```lean
  · show distSet A hA x * _ = 0; rw [z0 hA x hx, zero_mul]
  · show distSet A hA x * inv (distSet A hA x + distSet B hB x) = 1
    rw [z0 hB x hx, show distSet A hA x + 0 = distSet A hA x by grind]
    exact mul_inv_cancel _ (fun e => by have := hD x; rw [z0 hB x hx] at this; grind)
```

- `x ∈ A`：分子 `= 0`，`0 * … = 0`。
- `x ∈ B`：`d(x, B) = 0`，式子化成 `d(x, A) * d(x, A)⁻¹`，用 `mul_inv_cancel` 得 `1`；需要 `d(x, A) ≠ 0`，這由 `hD`（此時分母就是 `d(x, A)`）得到。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `ClosedM` (def) | 序列閉：集合中收斂序列的極限仍在集合中 | 定義 |
| `ContM` (def) | `f : X → ℝ` 在每點 ε-δ 連續 | 定義 |
| `distSet_ex` | `{−d(x, a) : a ∈ A}` 有上確界 | `completeness`，上界取 `0` |
| `distSet` (def) | `d(x, A) = −sup{−d(x, a)}` | `Classical.choose` |
| `distSet_le` | `a ∈ A` ⇒ `d(x, A) ≤ d(x, a)` | 上確界是上界，取負號 |
| `distSet_nonneg` | `0 ≤ d(x, A)` | `0` 是上界 ⇒ 上確界 `≤ 0` |
| `distSet_approx` | 對 `ε > 0` 有 `a ∈ A` 使 `d(x, a) < d(x, A) + ε` | 第 12 章的 `exists_lt_of_sup` |
| `abs_distSet_sub` | `|d(y, A) − d(x, A)| ≤ d(y, x)` | `distSet_lip` 用兩次，`grind` 展開絕對值 |
| `quot_bound` | `Q/2 ≤ P`、`|aQ − bP| ≤ 3tQ`、`6t < εQ` ⇒ `|a/P − b/Q| < ε` | 化成 `|aQ − bP|·(PQ)⁻¹`，再逐項放大 |

## 本章值得注意的 Lean 寫法

- **`noncomputable def`**：定義裡用到 `Classical.choose`（非建構性的選擇），Lean 無法產生可執行的程式碼，必須加 `noncomputable`。
- **以 sup 造 inf**：`distSet` 用 `−sup(−S)` 表示 `inf S`，這是只有上確界公理時的標準技巧。
- **`obtain ⟨Q, hQd⟩ : ∃ Q, Q = … := ⟨_, rfl⟩`**：人為「引入一個名字 `Q`」代表一個長式子，同時記住等式 `hQd`，讓後續 `rw` 可以在兩種寫法之間切換。
- **`refine quot_bound (t := d y x) hQ ?_ ?_ ?_`**：`(t := …)` 是**具名引數**，明確指定隱式參數 `t` 的值，因為 Lean 無法從目標中推斷出它。
- **`em p`**：排中律 `p ∨ ¬p`，搭配 `rcases` 分情況。
- **`exfalso`**：把目標換成 `False`（「這個分支不可能發生，我要推出矛盾」）。
- **`calc`**（在 `q4` 中）：一連串等式的鏈式證明，每一步 `_ = … := by …` 證明相鄰兩項相等。
- **`LinearOrderedField.min`、`lt_min`、`min_le_left`**：取兩數較小者當 `δ`，是 ε-δ 證明中同時滿足兩個條件的標準做法。
- **用 `1 + 1 + 1 + 1` 表示 `4`**：本庫的實數沒有方便的數字字面值，常數都寫成 `1` 的和。

## 小結

本章在第 85 章的度量空間 `MetricSp` 上，定義點到集合的距離 `distSet`、證明它 1-Lipschitz、在閉集上為 0 等價於屬於集合，最後用顯式公式 `d(x,A)/(d(x,A)+d(x,B))` 證明 Urysohn 引理。這是「一般拓樸」系列（第 81–86 章）的最後一章；就目前的原始碼來看，沒有其他模組 `import Minilib.UrysohnMetric`，它是這條依賴鏈的終點。接下來第 87 章（`NormedSpace`）轉向泛函分析的另一條主線：賦範空間。
