# 第 147 章　Wallis：Wallis 乘積公式

> 原始檔：`Minilib/Wallis.lean`（約 91 行）　依賴：`WallisPrep`（第 146 章）　新增公理：無

## 本章重點

本章證明 **Wallis 乘積公式**（John Wallis，1655 年）：

```
π/2 = (2·2)/(1·3) · (4·4)/(3·5) · (6·6)/(5·7) · ⋯
```

在 Lean 裡寫成：部分乘積 `wallis k = ∏_{j<k} (2j+2)²/((2j+1)(2j+3))` 滿足 `2·wallis k → π`（招牌定理 `tendsTo_wallis`）。證明方法是「夾擠」：利用上一章的 `Iₙ = ∫₀^π sinⁿ` 遞減與封閉形式，得到 `π·(2k+1)/(2k+2) ≤ 2·wallis k ≤ π`（`wallis_bounds`），兩邊夾住，令 `k → ∞` 即可。Wallis 公式是之後第 189 章（`Stirling`）證明 Stirling 公式 `n! ≈ √(2πn)(n/e)ⁿ` 時用來確定常數 `√(2π)` 的關鍵。

## 數學背景

### 無窮乘積

就像無窮級數是「部分和的極限」，**無窮乘積**是「部分乘積的極限」。Wallis 公式說：把 `(2·2)/(1·3)`、`(4·4)/(3·5)`、… 一項一項乘下去，結果會越來越接近 `π/2`。前幾個部分乘積：

```
k = 1：4/3 ≈ 1.333
k = 2：(4/3)(16/15) ≈ 1.422
k = 3：(4/3)(16/15)(36/35) ≈ 1.463
⋯ → π/2 ≈ 1.5708
```

收斂得很慢，但確實收斂。

### 用積分夾出 π

沿用第 146 章的記號 `Iₙ = ∫₀^π sinⁿ x dx`，以及

```
wP k = ∏_{j<k} (2j+1)/(2j+2)     （I₂ₖ   = π·wP k）
wQ k = ∏_{j<k} (2j+2)/(2j+3)     （I₂ₖ₊₁ = 2·wQ k）
```

**觀察 1（`wQ_eq`）**：把 `wQ k` 除以 `wP k`，每一項是

```
[(2j+2)/(2j+3)] / [(2j+1)/(2j+2)] = (2j+2)² / ((2j+1)(2j+3))
```

正好是 Wallis 乘積的第 j 項，所以 `wQ k = wallis k · wP k`。

**觀察 2（`wallis_bounds`）**：由 `Iₙ` 遞減，`I₂ₖ₊₂ ≤ I₂ₖ₊₁ ≤ I₂ₖ`。代入封閉形式：

```
π·wP(k+1) ≤ 2·wQ k ≤ π·wP k
```

而 `wP(k+1) = wP k·(2k+1)/(2k+2)`、`wQ k = wallis k·wP k`，全部除以正數 `wP k`：

```
π·(2k+1)/(2k+2) ≤ 2·wallis k ≤ π
```

**觀察 3（`tendsTo_wallis`）**：上式給出 `0 ≤ π − 2·wallis k ≤ π − π(2k+1)/(2k+2) = π/(2k+2)`，而 `π/(2k+2) → 0`。所以 `2·wallis k → π`。

## 定義與符號

```lean
/-- Wallis 部分乘積 `Π_{j<k} (2j+2)² / ((2j+1)(2j+3))`。 -/
noncomputable def wallis : Nat → Real
  | 0 => 1
  | k + 1 => wallis k * ((natCast k + natCast k + 1 + 1) * (natCast k + natCast k + 1 + 1))
      * inv (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1 + 1)
```

用遞迴定義連乘積：`wallis 0 = 1`（空乘積），`wallis (k+1) = wallis k · (2k+2)² · (2k+1)⁻¹ · (2k+3)⁻¹`。這裡 `natCast k + natCast k` 代表實數 `2k`，`inv` 是倒數。

另外沿用第 146 章的 `sinI`、`wP`、`wQ`，以及第 17 章（`Sequence`）的數列極限：

```lean
def SeqTendsTo (u : Nat → F) (L : F) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → abs (u n - L) < ε
```

意思是：對任何 `ε > 0`，都找得到 `N`，使得 `n ≥ N` 之後 `|uₙ − L| < ε`。

## 招牌定理精講

### 定理：`Minilib.FTC.wallis_bounds`

- **Lean 敘述**：

  ```lean
  /-- `π·(2k+1)/(2k+2) ≤ 2·wallis k ≤ π`。 -/
  theorem wallis_bounds (k : Nat) :
      pi * ((natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)) ≤ 2 * wallis k ∧
        2 * wallis k ≤ pi := by
  ```

- **白話翻譯**：對每個 `k`，`π·(2k+1)/(2k+2) ≤ 2·wallis k` 而且 `2·wallis k ≤ π`。
- **證明思路**：見上面「觀察 2」：用 `sinI_succ_le` 兩次得到 `I₂ₖ₊₂ ≤ I₂ₖ₊₁ ≤ I₂ₖ`，代入封閉形式後約去 `wP k`。
- **Lean 證明逐段解說**：

  ```lean
    have hP := wP_pos k
    have h1 := sinI_succ_le (2 * k + 1)
    have h2 := sinI_succ_le (2 * k)
    rw [sinI_odd, wQ_eq] at h1 h2
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, sinI_even] at h1
    rw [sinI_even] at h2
  ```

  - `h1 : sinI (2k+1+1) ≤ sinI (2k+1)`，`h2 : sinI (2k+1) ≤ sinI (2k)`。
  - `rw [sinI_odd, wQ_eq] at h1 h2` 同時改寫兩個假設：把 `sinI (2k+1)` 換成 `2·wQ k`，再換成 `2·(wallis k·wP k)`。
  - `h1` 左邊的 `2k+1+1` 先用 `omega` 寫成 `2(k+1)`，才能套 `sinI_even` 變成 `π·wP (k+1)`；`h2` 右邊直接套 `sinI_even` 變成 `π·wP k`。

  ```lean
    have h1' : pi * ((natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)) * wP k
        ≤ 2 * wallis k * wP k := by
      have : pi * wP (k + 1) = pi * ((natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)) * wP k := by
        show pi * (wP k * (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)) = _; grind
      grind
    exact ⟨le_of_mul_le_mul_pos hP h1', le_of_mul_le_mul_pos hP (by grind)⟩
  ```

  - `h1'` 把 `h1` 整理成「`(下界)·wP k ≤ (2·wallis k)·wP k`」的形狀：先依定義展開 `wP (k+1)`，再由 `grind` 重排。
  - 最後用本章的小引理 `le_of_mul_le_mul_pos`（若 `P > 0` 且 `a·P ≤ b·P`，則 `a ≤ b`）兩邊約去 `wP k`，分別得到下界與上界；`⟨…, …⟩` 組成「且」。

### 定理：`Minilib.FTC.tendsTo_wallis`

- **Lean 敘述**：

  ```lean
  /-- **Wallis 乘積** `2·Π_{j<k} (2j+2)²/((2j+1)(2j+3)) → π`。 -/
  theorem tendsTo_wallis : SeqTendsTo (fun k => 2 * wallis k) pi := by
  ```

- **白話翻譯**：數列 `2·wallis k` 收斂到 `π`，也就是 Wallis 乘積等於 `π/2`。
- **證明思路**：給定 `ε > 0`，用阿基米德性質取整數 `N > π/ε`。對 `k ≥ N`，令 `a = 2k + 2`，則 `a > k ≥ N > π/ε`，所以 `π/a < ε`。由 `wallis_bounds`，`π − π/a ≤ 2·wallis k ≤ π`，因此 `|2·wallis k − π| ≤ π/a < ε`。
- **Lean 證明逐段解說**：

  ```lean
    intro ε hε
    have hpi := pi_pos
    obtain ⟨N, hN⟩ := archimedean (pi * inv ε)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨lo, hi⟩ := wallis_bounds k
  ```

  展開極限定義：取出 `ε`，用 `archimedean` 找 `N` 使 `π·ε⁻¹ < N`，再取任意 `k ≥ N`，並拿出上下界 `lo`、`hi`。

  ```lean
    obtain ⟨a, ha⟩ : ∃ a, a = natCast k + natCast k + 1 + 1 := ⟨_, rfl⟩
    rw [← ha, show natCast k + natCast k + 1 = a - 1 by grind] at lo
  ```

  為 `2k + 2` 取名 `a`（引入新名字的慣用技巧），並把下界寫成 `π·((a − 1)·a⁻¹) ≤ 2·wallis k`。

  ```lean
    have hkN := natCast_le_natCast hk
    have hk0 := natCast_nonneg k
    have ha0 : 0 < a := by grind
    have ea := inv_cancel_pos ha0
    have hie : inv ε * ε = 1 := inv_mul_cancel ε (fun e => hε.2 e.symm)
    have h1 := mul_lt_mul_right (show pi * inv ε < a by grind) hε
    rw [mul_assoc, hie, mul_one] at h1
    have h2 := mul_lt_mul_right h1 (inv_pos ha0)
    have e : a * ε * inv a = ε := by rw [mul_assoc, CommRing.mul_comm ε, ← mul_assoc, ea, one_mul]
    rw [e] at h2
  ```

  一步步推出 `π·a⁻¹ < ε`：
  - `π·ε⁻¹ < a`（因為 `π/ε < N ≤ k < a`，由 `grind` 推出）；
  - 兩邊乘 `ε`：`π < a·ε`（`h1`）；
  - 兩邊乘 `a⁻¹`：`π·a⁻¹ < a·ε·a⁻¹ = ε`（`h2`）。

  ```lean
    have e2 : pi * ((a - 1) * inv a) = pi - pi * inv a := by grind
    rw [e2] at lo
    show LinearOrderedField.abs (2 * wallis k - pi) < ε
    grind [LinearOrderedField.abs]
  ```

  下界化成 `π − π/a ≤ 2·wallis k`。最後 `grind [LinearOrderedField.abs]` 讓 `grind` 展開絕對值的定義，結合 `lo`、`hi`、`h2` 推出 `|2·wallis k − π| < ε`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `inv_cancel_pos` | `a > 0` 則 `a·a⁻¹ = 1` | `mul_inv_cancel` 加上 `a ≠ 0` |
| `wQ_eq` | `wQ k = wallis k · wP k` | 對 k 歸納，展開三個遞迴定義後 `grind`（需要 `2k+1`、`2k+2` 的倒數消去） |
| `le_of_mul_le_mul_pos` | `P > 0` 且 `a·P ≤ b·P` 則 `a ≤ b` | 分情形：若 `b < a`，乘上 `P` 得 `b·P < a·P`，矛盾 |

## 本章值得注意的 Lean 寫法

- **`rw [...] at h1 h2`**：一次改寫多個假設。
- **`rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, sinI_even] at h1`**：先用 `omega` 證明自然數等式並改寫，讓式子變成 `sinI_even` 能比對的形狀，再接著改寫。這種「先調整形狀再套定理」的技巧在形式化中非常常見。
- **`grind [LinearOrderedField.abs]`**：在 `grind` 後面的方括號裡放一個定義名稱，叫它在推理時展開這個定義。這裡絕對值 `abs` 被展開成「若 x ≥ 0 則 x 否則 −x」，`grind` 再分情形處理。
- **`obtain ⟨a, ha⟩ : ∃ a, a = … := ⟨_, rfl⟩`**：為複雜式子取新名字（第 143 章也用過）。
- **`by_cases hab : a ≤ b`**：在 `le_of_mul_le_mul_pos` 中對命題分情形（成立／不成立）。

## 小結

本章用第 146 章的封閉形式與遞減性，夾出 `π·(2k+1)/(2k+2) ≤ 2·wallis k ≤ π`，再用 ε-N 論證證明 Wallis 乘積 `2·wallis k → π`。第 189 章（`Stirling`）會透過它的依賴鏈使用本章（`Stirling` 直接 `import Minilib.Wallis`），用 Wallis 公式定出 Stirling 公式中的常數 `√(2π)`。
