# 第 146 章　WallisPrep：`∫₀^π sinⁿ` 的遞減性與封閉形式

> 原始檔：`Minilib/WallisPrep.lean`（約 98 行）　依賴：`SinPowIntegral`（第 139 章）、`TrigIneq`（第 67 章）　新增公理：無

## 本章重點

本章是下一章 Wallis 乘積公式的「準備工作」。令 `Iₙ = ∫₀^π sinⁿ x dx`，本章證明三件事：

1. **遞減**：`Iₙ₊₁ ≤ Iₙ`（`sinI_succ_le`），因為在 `[0, π]` 上 `0 ≤ sin x ≤ 1`。
2. **偶數次的封閉形式**：`I₂ₖ = π · (1/2)(3/4)⋯((2k−1)/(2k))`（`sinI_even`）。
3. **奇數次的封閉形式**：`I₂ₖ₊₁ = 2 · (2/3)(4/5)⋯((2k)/(2k+1))`（`sinI_odd`）。

這兩個連乘積在本章分別叫 `wP k` 與 `wQ k`。第 147 章（`Wallis`）會把「遞減」與「封閉形式」結合起來，夾出 Wallis 公式。

## 數學背景

### 從遞迴公式到封閉形式

第 139 章（`SinPowIntegral`）已經用分部積分證出**遞迴公式**（reduction formula，把高次積分化成低次積分的公式）：

```
(n + 2)·Iₙ₊₂ = (n + 1)·Iₙ
```

也就是 `Iₙ₊₂ = (n+1)/(n+2) · Iₙ`。只要知道起點 `I₀ = π`、`I₁ = 2`，就能一路往上算：

```
I₂ = (1/2)·π           I₃ = (2/3)·2
I₄ = (3/4)(1/2)·π      I₅ = (4/5)(2/3)·2
⋯                      ⋯
```

偶數與奇數各成一條鏈，所以分開處理。一般地：

```
I₂ₖ   = π · ∏_{j<k} (2j+1)/(2j+2)
I₂ₖ₊₁ = 2 · ∏_{j<k} (2j+2)/(2j+3)
```

### 為什麼遞減

在 `0 ≤ x ≤ π` 時 `0 ≤ sin x ≤ 1`，所以 `sinⁿ⁺¹ x = sinⁿ x · sin x ≤ sinⁿ x · 1`。被積函數逐點變小，積分也跟著變小（積分的**單調性**）。

### 這兩件事為什麼重要

由遞減性 `I₂ₖ₊₁ ≤ I₂ₖ ≤ I₂ₖ₋₁`，代入封閉形式，就能把 `π` 夾在兩個有理數連乘積之間——這正是 Wallis 公式 `π/2 = (2·2)/(1·3) · (4·4)/(3·5) · ⋯` 的來源（見第 147 章）。

## 定義與符號

```lean
/-- `Iₙ = ∫₀^π sinⁿ`。 -/
noncomputable def sinI (n : Nat) : Real := integral (fun x => npow (sin x) n) 0 pi
```

`sinI n` 就是 `Iₙ = ∫₀^π (sin x)ⁿ dx`。`npow` 是 n 次方（第 3 章），`integral f a b` 是積分（第 57 章）。

```lean
/-- `Π_{j<k} (2j+1)/(2j+2)`。 -/
noncomputable def wP : Nat → Real
  | 0 => 1
  | k + 1 => wP k * (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)

/-- `Π_{j<k} (2j+2)/(2j+3)`。 -/
noncomputable def wQ : Nat → Real
  | 0 => 1
  | k + 1 => wQ k * (natCast k + natCast k + 1 + 1) * inv (natCast k + natCast k + 1 + 1 + 1)
```

兩者都用**遞迴**定義連乘積：

- `wP 0 = 1`（空乘積），`wP (k+1) = wP k · (2k+1)/(2k+2)`。例如 `wP 2 = (1/2)(3/4) = 3/8`。
- `wQ 0 = 1`，`wQ (k+1) = wQ k · (2k+2)/(2k+3)`。例如 `wQ 2 = (2/3)(4/5) = 8/15`。

其中 `2k` 寫成 `natCast k + natCast k`（把自然數 k 轉成實數後自己加自己），`inv` 是倒數。

## 招牌定理精講

### 定理：`Minilib.FTC.sinI_succ_le`

- **Lean 敘述**：

  ```lean
  /-- **`Iₙ₊₁ ≤ Iₙ`**。 -/
  theorem sinI_succ_le (n : Nat) : sinI (n + 1) ≤ sinI n :=
  ```

- **白話翻譯**：對每個自然數 `n`，`∫₀^π sinⁿ⁺¹ ≤ ∫₀^π sinⁿ`。
- **證明思路**：積分單調性。只要證明 `[0, π]` 上逐點 `sinⁿ⁺¹ x ≤ sinⁿ x`；這來自 `0 ≤ sin x ≤ 1`。
- **Lean 證明逐段解說**：

  ```lean
    integral_mono (le_of_lt pi_pos) (continuousOn_sin_pow (n + 1) 0 pi) (continuousOn_sin_pow n 0 pi)
      (fun x h0 h1 => by
        have hs := sin_nonneg_of_le_pi h0 h1
        have h1' := le_trans _ _ _ (le_abs_self (sin x)) (abs_sin_le_one x)
        have := mul_le_mul_right h1' (npow_nonneg hs n)
        show npow (sin x) n * sin x ≤ npow (sin x) n; grind)
  ```

  - `integral_mono` 的四個前提依序是：`0 ≤ π`、兩個被積函數的連續性（第 139 章的 `continuousOn_sin_pow`）、逐點不等式。
  - 逐點不等式裡：`hs` 是 `0 ≤ sin x`（因為 `0 ≤ x ≤ π`）；`h1'` 是 `sin x ≤ |sin x| ≤ 1`；`this` 是兩邊乘上非負的 `sinⁿ x`，得 `sin x · sinⁿ x ≤ 1 · sinⁿ x`。
  - `show npow (sin x) n * sin x ≤ npow (sin x) n` 把目標中的 `npow (sin x) (n+1)` 依定義展開成 `npow (sin x) n * sin x`，然後 `grind` 收尾。

### 定理：`Minilib.FTC.sinI_even`

- **Lean 敘述**：

  ```lean
  /-- **`I₂ₖ = π·wP k`**。 -/
  theorem sinI_even (k : Nat) : sinI (2 * k) = pi * wP k := by
  ```

- **白話翻譯**：對每個 `k`，`∫₀^π sin²ᵏ x dx = π · ∏_{j<k} (2j+1)/(2j+2)`。
- **證明思路**：對 `k` 歸納。`k = 0`：`I₀ = π = π · 1`。歸納步驟：遞迴公式 `(2k+2)·I₂ₖ₊₂ = (2k+1)·I₂ₖ` 解出 `I₂ₖ₊₂ = I₂ₖ·(2k+1)/(2k+2)`，代入歸納假設 `I₂ₖ = π·wP k`，正好是 `π·wP (k+1)`。
- **Lean 證明逐段解說**：

  ```lean
    induction k with
    | zero => show integral (fun x => npow (sin x) 0) 0 pi = pi * 1; rw [sin_pow_zero, mul_one]
  ```

  基底：`show` 把 `sinI (2 * 0)` 與 `wP 0` 都依定義展開；`sin_pow_zero` 說 `∫₀^π sin⁰ = π`。

  ```lean
    | succ k ih =>
      have r := sin_pow_reduction (2 * k)
      rw [natCast_two_mul] at r
      have hd := two_k_pos k
      have hinv : (natCast k + natCast k + 1 + 1) * inv (natCast k + natCast k + 1 + 1) = 1 :=
        mul_inv_cancel _ (fun e => (show (0 : Real) < natCast k + natCast k + 1 + 1 by grind).2 e.symm)
      have := solve_lin r hinv
      show sinI (2 * k + 2) = pi * (wP k * (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1))
      unfold sinI; rw [this]; unfold sinI at ih; rw [ih]; grind
  ```

  - `r`：第 139 章的遞迴公式在 `n = 2k` 的情形，`(2k + 1 + 1)·I₂ₖ₊₂ = (2k + 1)·I₂ₖ`；`natCast_two_mul` 把 `natCast (2 * k)` 改寫成 `natCast k + natCast k`。
  - `hinv`：`(2k+2)·(2k+2)⁻¹ = 1`，需要 `2k+2 ≠ 0`。
  - `solve_lin r hinv`：本章的小工具，從 `d·X = e·Y` 與 `d·d⁻¹ = 1` 解出 `X = Y·e·d⁻¹`，也就是 `I₂ₖ₊₂ = I₂ₖ·(2k+1)·(2k+2)⁻¹`。
  - `show` 把目標寫成 `sinI (2*k+2) = π·(wP k·(2k+1)·(2k+2)⁻¹)`（`2*(k+1)` 依定義就是 `2*k+2`，`wP (k+1)` 依定義展開）。
  - 最後展開 `sinI`、用 `this` 改寫左邊、再用歸納假設 `ih` 把 `I₂ₖ` 換成 `π·wP k`，`grind` 整理乘法順序。

### 定理：`Minilib.FTC.sinI_odd`

- **Lean 敘述**：

  ```lean
  /-- **`I₂ₖ₊₁ = 2·wQ k`**。 -/
  theorem sinI_odd (k : Nat) : sinI (2 * k + 1) = 2 * wQ k := by
  ```

- **白話翻譯**：對每個 `k`，`∫₀^π sin²ᵏ⁺¹ x dx = 2 · ∏_{j<k} (2j+2)/(2j+3)`。
- **證明思路**：與 `sinI_even` 完全平行，起點換成 `I₁ = 2`，遞迴公式取 `n = 2k+1`：`(2k+3)·I₂ₖ₊₃ = (2k+2)·I₂ₖ₊₁`。
- **Lean 證明逐段解說**：

  ```lean
    induction k with
    | zero => show integral (fun x => npow (sin x) 1) 0 pi = 2 * 1; rw [sin_pow_one, mul_one]
    | succ k ih =>
      have r := sin_pow_reduction (2 * k + 1)
      rw [show natCast (2 * k + 1) = natCast k + natCast k + 1 by rw [← natCast_two_mul]; rfl] at r
      -- …（省略：hd、hinv 與偶數情形相同，只是多一個 + 1）
      have := solve_lin r hinv
      show sinI (2 * k + 1 + 2) = 2 * (wQ k * (natCast k + natCast k + 1 + 1) * inv (natCast k + natCast k + 1 + 1 + 1))
      unfold sinI; rw [this]; unfold sinI at ih; rw [ih]; grind
  ```

  基底用 `sin_pow_one`（`∫₀^π sin = 2`）。歸納步驟中，`natCast (2k+1) = natCast k + natCast k + 1` 的證明是：先反向用 `natCast_two_mul` 把右邊的 `natCast k + natCast k` 變回 `natCast (2 * k)`，剩下 `natCast (2k+1) = natCast (2k) + 1` 依 `natCast` 的定義直接成立（`rfl`）。其餘與偶數情形相同。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `two_k_pos` | `0 < 2k + 1`（實數） | `natCast_nonneg` 加 `grind` |
| `wP_pos` | `wP k > 0` | 對 k 歸納，正數乘正數、正數的倒數為正 |
| `wQ_pos` | `wQ k > 0` | 同上 |
| `solve_lin` | 由 `d·X = e·Y`、`d·d⁻¹ = 1` 得 `X = Y·e·d⁻¹` | `X = X·(d·d⁻¹)` 再 `grind` |
| `natCast_two_mul` | `natCast (2k) = natCast k + natCast k` | `omega` 把 `2*k` 改成 `k+k`，再 `natCast_add` |

## 本章值得注意的 Lean 寫法

- **用模式比對定義遞迴函式**：

  ```lean
  noncomputable def wP : Nat → Real
    | 0 => 1
    | k + 1 => wP k * …
  ```

  型別寫成 `Nat → Real`，然後直接列出 `0` 和 `k + 1` 兩種情形。這是 Lean 定義數列最常見的方式，相當於數學上的遞迴定義。
- **`induction k with | zero => … | succ k ih => …`**：數學歸納法。`zero` 是基底情形，`succ k ih` 是「假設對 k 成立（`ih`），證明對 k+1 成立」。
- **`show` 搭配定義展開**：`sinI (2 * (k+1))` 和 `sinI (2 * k + 2)` 在 Lean 眼中「依定義相等」（自然數的乘法會被計算化簡），所以可以直接用 `show` 換成比較好處理的寫法。
- **`unfold sinI at ih`**：把假設 `ih` 中的 `sinI` 也展開，讓它和目標的形式一致，才能用 `rw [ih]`。
- **小工具引理 `solve_lin`**：把「解一次方程式」這種重複出現的代數步驟抽成一個引理，讓偶、奇兩個證明可以共用。

## 小結

本章把第 139 章的遞迴公式「解開」，得到 `I₂ₖ = π·wP k`、`I₂ₖ₊₁ = 2·wQ k` 兩個封閉形式，並證明 `Iₙ` 遞減與 `wP`、`wQ` 為正。下一章第 147 章（`Wallis`）會 `import Minilib.WallisPrep`，利用 `I₂ₖ₊₁ ≤ I₂ₖ ≤ I₂ₖ₋₁` 把 π 夾住，證出 Wallis 乘積公式。
