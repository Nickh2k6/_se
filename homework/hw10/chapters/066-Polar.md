# 第 66 章　Polar：複數的極座標

> 原始檔：`Minilib/Polar.lean`（約 100 行）　依賴：`Pi`（第 65 章）　新增公理：無

## 本章重點

這一章證明了「每個非零複數都可以寫成 `|z| · (cos θ + i sin θ)`」，也就是高中學過的**極座標形式**（polar form）。招牌定理有兩個：`polar_unit`（長度為 1 的複數一定是某個 `cis θ`，而且 `θ` 可以挑在 `[0, 2π)` 裡）以及 `polar`（任意非零複數 `z = |z| · cis θ`）。為了做到這件事，本章先補上兩個三角函數的基本事實：`cos` 是偶函數、`sin` 是奇函數，以及 `sin` 在 `[0, π]` 上非負。後面的單位根（第 179 章）、代數基本定理（第 176 章）、最大模原理（第 178 章）等都會用到這裡的極座標。

## 數學背景

**極座標**的想法：平面上一個點除了用 `(x, y)` 描述，也可以用「離原點多遠 `r`」與「從正 x 軸轉了多少角度 `θ`」描述，兩者的關係是 `x = r cos θ`、`y = r sin θ`。換成複數的語言就是

```
z = x + y i = r (cos θ + i sin θ) = r · cis θ
```

其中 `cis θ` 是 `cos θ + i sin θ` 的縮寫（在第 64 章 `CExp` 定義），`r = |z|` 是複數的絕對值（長度）。

課本常常把這件事當作「顯然」，但嚴格證明其實要回答：**給定 `x² + y² = 1`，為什麼一定找得到 `θ` 使 `cos θ = x` 且 `sin θ = y`？** 本章的紙筆證明是：

1. 因為 `x² ≤ x² + y² = 1`，所以 `-1 ≤ x ≤ 1`。
2. `cos` 在 `[0, π]` 上連續，`cos 0 = 1`、`cos π = -1`。由**中間值定理**（IVT，intermediate value theorem：連續函數在區間兩端取值 `A`、`B`，則介於 `A`、`B` 之間的每個值都會被取到；第 14 章）找到 `θ₀ ∈ [0, π]` 使 `cos θ₀ = x`。
3. 由 `sin² θ₀ + cos² θ₀ = 1` 得 `sin² θ₀ = y²`，所以 `sin θ₀ = ±y`。又 `θ₀ ∈ [0, π]` 時 `sin θ₀ ≥ 0`。
   - 若 `y ≥ 0`：兩個非負數平方相等就相等，`sin θ₀ = y`，取 `θ = θ₀`。
   - 若 `y < 0`：則 `sin θ₀ = -y`，取 `θ = 2π − θ₀`。因為 `cos` 是偶函數、`sin` 是奇函數、且週期為 `2π`，`cos(2π − θ₀) = cos θ₀ = x`、`sin(2π − θ₀) = −sin θ₀ = y`。
4. 一般非零 `z`：把它除以自己的長度 `|z|`，得到單位複數 `z / |z|`，套上一步得到 `θ`，再乘回 `|z|` 即可。

注意：本章**刻意不證明 `θ` 的唯一性**（也就是不定義「輻角函數」`arg`），只證明存在。

## 定義與符號

本章沒有新定義，沿用以下前面章節的東西：

- `pi`、`halfPi`（第 65 章 `Pi`）：本庫把 `halfPi` 定義成「`cos` 的第一個正零點」，再令 `pi = halfPi + halfPi`。所以 `2π` 在程式碼裡寫成 `pi + pi`。
- `cis`（第 64 章 `CExp`）：`noncomputable def cis (y : Real) : Complex := ⟨cos y, sin y⟩`，實部 `cos y`、虛部 `sin y`。
- `normSq`、`abs`（第 62 章 `Complex`）：`normSq z = z.re * z.re + z.im * z.im` 是長度的平方；`abs z = Real.sqrt (normSq z)` 是長度。
- 本庫的 `<` 定義成 `a ≤ b ∧ a ≠ b`（第 4 章 `Order`），所以證明 `0 < abs z` 時會看到用 `⟨…, …⟩` 拼出「`≤` 且 `≠`」兩部分。

## 招牌定理精講

### 定理：`Minilib.Complex.polar_unit`

- **Lean 敘述**：

```lean
theorem polar_unit {z : Complex} (h : normSq z = 1) :
    ∃ θ, 0 ≤ θ ∧ θ < pi + pi ∧ z = cis θ := by
```

- **白話翻譯**：`z` 是一個複數；前提 `h` 說 `z` 的長度平方是 1（也就是 `z` 落在單位圓上）。結論：存在角度 `θ`，滿足 `0 ≤ θ < 2π`，而且 `z = cos θ + i sin θ`。一句話：**單位圓上的每個點都是某個 `cis θ`，`θ ∈ [0, 2π)`**。

- **證明思路**：就是「數學背景」中的步驟 1–3：先夾出 `-1 ≤ Re z ≤ 1`，用中間值定理找 `θ₀ ∈ [0, π]` 使 `cos θ₀ = Re z`，再依 `Im z` 的正負選 `θ₀` 或 `2π − θ₀`。

- **Lean 證明逐段解說**：

**第一段：準備 `Re z` 的範圍。**

```lean
  have hn : z.re * z.re + z.im * z.im = 1 := h
  have hre1 : z.re ≤ 1 := le_of_mul_self_le zero_le_one (by have := sq_nonneg z.im; grind)
  have hre2 : -z.re ≤ 1 := le_of_mul_self_le zero_le_one (by have := sq_nonneg z.im; grind)
  have hpi := pi_pos
```

`hn` 只是把 `normSq z = 1` 展開成實部虛部的式子（因為 `normSq` 的定義就是這個，Lean 可以直接接受，這叫「定義上相等」）。`le_of_mul_self_le`（第 15 章 `Sqrt`）說：若 `0 ≤ y` 且 `x * x ≤ y * y`，則 `x ≤ y`。這裡取 `y = 1`，需要的 `Re z · Re z ≤ 1 · 1` 由 `grind` 從 `hn` 和 `Im z · Im z ≥ 0` 推出。對 `-Re z` 做同樣的事，就得到 `-1 ≤ Re z ≤ 1`。`hpi : 0 < pi` 先準備好給後面用。

**第二段：中間值定理。**

```lean
  obtain ⟨θ0, h0, hπ, hc⟩ := IVT (f := fun t => -cos t) (c := -z.re) (le_of_lt hpi)
    (fun t _ _ => continuousAt_neg (continuousAt_of_deriv (deriv_cos t)))
    (by show -cos 0 ≤ -z.re; rw [cos_zero]; grind) (by show -z.re ≤ -cos pi; rw [cos_pi]; grind)
  have hc' : cos θ0 = z.re := by have : -cos θ0 = -z.re := hc; grind
```

本庫的 `IVT` 是「`f a ≤ c ≤ f b` 就找得到 `x`」的**遞增方向**版本。但 `cos` 從 `cos 0 = 1` 降到 `cos π = -1` 是往下走，所以這裡巧妙地改用 `f t = -cos t`、目標值 `c = -Re z`：`-cos 0 = -1 ≤ -Re z ≤ 1 = -cos π`。連續性來自「可微 ⇒ 連續」（`continuousAt_of_deriv`）加上「取負號保持連續」（`continuousAt_neg`），`deriv_cos t` 給出 `cos` 在 `t` 的導數。`obtain` 把存在性結論拆成 `θ0` 和三個性質：`0 ≤ θ0`、`θ0 ≤ π`、`-cos θ0 = -Re z`；`hc'` 再把負號消掉。

**第三段：`sin θ₀` 的平方。**

```lean
  have hsn := sin_nonneg_of_le_pi h0 hπ
  have hss : sin θ0 * sin θ0 = z.im * z.im := by have := sin_sq_add_cos_sq θ0; rw [hc'] at this; grind
```

`hsn : 0 ≤ sin θ0` 來自本章的輔助定理 `sin_nonneg_of_le_pi`。`hss` 用 `sin² + cos² = 1` 加上 `cos θ0 = Re z`、`(Re z)² + (Im z)² = 1`，得到 `sin² θ0 = (Im z)²`。

**第四段：分兩種情況。**

```lean
  by_cases him : 0 ≤ z.im
  · refine ⟨θ0, h0, by grind, ext ?_ ?_⟩
    · exact hc'.symm
    · exact (eq_of_mul_self_eq hsn him hss).symm
```

`by_cases` 把證明拆成「`Im z ≥ 0`」與「不是」兩支。第一支直接取 `θ = θ0`：`θ0 ≤ π < 2π` 由 `grind` 處理；`ext` 是「兩個複數實部相等且虛部相等就相等」，`?_` 表示「這兩個留給後面證」。虛部用 `eq_of_mul_self_eq`（第 15 章：兩個非負數平方相等則本身相等）。

```lean
  · -- `Im z < 0`：取 `2π − θ₀`
    have hs : sin θ0 = -z.im := eq_of_mul_self_eq hsn (by grind) (by grind)
    have hθ0 : θ0 ≠ 0 := fun e => by rw [e, sin_zero] at hs; grind
    obtain ⟨hcn, hsn'⟩ := cos_neg_sin_neg θ0
    refine ⟨pi + pi - θ0, by grind, ⟨by grind, by grind⟩, ext ?_ ?_⟩
    · show z.re = cos (pi + pi - θ0)
      rw [show pi + pi - θ0 = -θ0 + (pi + pi) by grind, cos_add_two_pi, hcn, hc']
    · show z.im = sin (pi + pi - θ0)
      rw [show pi + pi - θ0 = -θ0 + (pi + pi) by grind, sin_add_two_pi, hsn', hs]; grind
```

第二支：此時 `-Im z > 0`，同樣用平方相等得到 `sin θ0 = -Im z`。接著要證 `θ0 ≠ 0`——因為若 `θ0 = 0`，`sin θ0 = 0` 會推出 `Im z = 0`，和 `Im z < 0` 矛盾。這是為了保證 `2π − θ0 < 2π`（嚴格小於）。注意 `θ < pi + pi` 在本庫是 `≤ ∧ ≠`，所以寫成 `⟨by grind, by grind⟩` 兩部分，第二部分正是靠 `hθ0`。最後把 `2π − θ0` 改寫成 `-θ0 + 2π`，用週期性 `cos_add_two_pi`／`sin_add_two_pi` 去掉 `2π`，再用偶／奇性 `hcn : cos (-θ0) = cos θ0`、`hsn' : sin (-θ0) = -sin θ0`。

### 定理：`Minilib.Complex.polar`

- **Lean 敘述**：

```lean
theorem polar {z : Complex} (hz : z ≠ 0) :
    ∃ θ, 0 ≤ θ ∧ θ < pi + pi ∧ z = ofReal (abs z) * cis θ := by
```

- **白話翻譯**：`z` 是非零複數。結論：存在 `θ ∈ [0, 2π)` 使 `z = |z| · cis θ`。這裡 `ofReal (abs z)` 是「把實數 `|z|` 看成虛部為 0 的複數」，這樣才能和複數 `cis θ` 相乘。

- **證明思路**：令 `w = z · (1/|z|)`，它的長度平方是 `|z|² · (1/|z|)² = 1`，對 `w` 用 `polar_unit` 得到 `w = cis θ`，於是 `|z| · cis θ = |z| · z / |z| = z`。

- **Lean 證明逐段解說**：

```lean
  have ha : 0 < abs z := ⟨abs_nonneg z, fun e => hz (abs_eq_zero e.symm)⟩
  have hk := Field.mul_inv_cancel (abs z) (Ne.symm ha.right)
```

先證 `|z| > 0`。因為 `<` 是「`≤` 且 `≠`」，所以用 `⟨…, …⟩` 給兩部分：`abs_nonneg` 給 `0 ≤ |z|`；第二部分是「若 `0 = |z|` 則 `z = 0`，和 `hz` 矛盾」。`hk` 是 `|z| · |z|⁻¹ = 1`。

```lean
  obtain ⟨θ, h0, h1, hw⟩ := polar_unit (z := z * ofReal (Field.inv (abs z))) (by
    rw [normSq_mul, normSq_ofReal, ← mul_self_abs]; grind)
```

對 `w = z · |z|⁻¹` 套用 `polar_unit`。要先證 `normSq w = 1`：`normSq_mul` 說長度平方對乘法可乘，`normSq_ofReal` 算出實數的長度平方，`mul_self_abs` 把 `normSq z` 換回 `|z| · |z|`，剩下的 `|z|·|z|·|z|⁻¹·|z|⁻¹ = 1` 交給 `grind`（它會用到 `hk`）。

```lean
  refine ⟨θ, h0, h1, ?_⟩
  rw [← hw]
  apply ext
  · simp; grind
  · simp; grind
```

把 `θ` 交出去之後，目標是 `z = |z| · cis θ`；`rw [← hw]` 把 `cis θ` 換回 `z · |z|⁻¹`，然後用 `ext` 分實部、虛部，各自 `simp` 展開複數乘法再 `grind`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `Trig.cos_neg_sin_neg` | `cos(−x) = cos x` 且 `sin(−x) = −sin x` | 對 `x + (−x) = 0` 用加法公式，得到關於 `cos(−x)`、`sin(−x)` 的聯立方程，再配合 `sin²+cos²=1` 用 `grind` 解出 |
| `Trig.sin_nonneg_of_le_pi` | `0 ≤ x ≤ π` 時 `sin x ≥ 0` | 分 `x ≤ π/2`（`sin` 在 `[0, π/2]` 嚴格遞增，`sin 0 = 0`）與 `x > π/2`（令 `u = x − π/2`，`sin x = cos u`，而 `u ∈ [0, π/2]` 時 `cos u ≥ 0`） |

`cos_neg_sin_neg` 的紙筆版：令 `c = cos x`、`s = sin x`、`c' = cos(−x)`、`s' = sin(−x)`，加法公式給出 `0 = s c' + c s'`、`1 = c c' − s s'`。把它看成 `c'`、`s'` 的二元一次聯立方程，係數行列式是 `−(s² + c²) = −1 ≠ 0`，唯一解就是 `c' = c`、`s' = −s`。

## 本章值得注意的 Lean 寫法

- **`obtain ⟨θ0, h0, hπ, hc⟩ := IVT …`**：把一個「存在 x 使得 A ∧ B ∧ C」的結果一次拆開，取名為見證 `θ0` 與三個性質。
- **具名參數 `(f := fun t => -cos t)`**：直接指定隱含參數 `f`、`c` 的值，不讓 Lean 自己猜。這裡特別重要，因為 Lean 無法從目標自動推出我們想用 `-cos`。
- **`obtain ⟨u, hu⟩ : ∃ u, u = x - halfPi := ⟨_, rfl⟩`**（在 `sin_nonneg_of_le_pi` 裡）：一個常見小技巧，用來「替一個式子取名字」，之後就能用 `u` 代替 `x - halfPi`。
- **`show … ; rw [show A = B by grind, …]`**：外層 `show` 把目標改寫成我們想看的樣子（必須定義上相等）；內層 `show A = B by grind` 臨時證一個等式立刻拿來改寫。
- **`constructor <;> grind`**：`constructor` 把 `A ∧ B` 拆成兩個目標，`<;>` 表示「對產生的每個目標都執行後面的策略指令」。
- **`by_cases h : P`**：依命題 `P` 成立與否分兩支（本庫使用古典邏輯，見第 2 章）。
- **`<` 的拆法**：因為本庫 `a < b` 定義為 `a ≤ b ∧ a ≠ b`，你會看到 `⟨h0, Ne.symm h2⟩` 這種寫法直接構造「嚴格小於」，以及用 `ha.right` 取出 `≠` 的部分。
- **`apply ext` 後接 `· simp; grind`**：複數相等化成實部、虛部兩個實數等式，各自展開後交給 `grind`。

## 小結

本章用中間值定理加上三角函數的奇偶性與週期性，嚴格證明了複數的極座標表示 `z = |z| · cis θ`。`import Minilib.Polar` 的模組有：第 67 章（`TrigIneq`）、第 134 章（`Leibniz`）、第 140 章（`FourierOrtho`）、第 145 章（`FejerKernel`）、第 176 章（`FTA`）、第 178 章（`MaxModulus`）、第 179 章（`RootsOfUnity`）；其中 `cos_neg_sin_neg` 與 `sin_nonneg_of_le_pi` 是很常被引用的小工具，`polar` 則是代數基本定理、單位根等章節處理複數時的基礎。
