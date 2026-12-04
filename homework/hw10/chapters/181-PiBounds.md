# 第 181 章　PiBounds：`π` 的估計 `3 < π < 3.2`

> 原始檔：`Minilib/PiBounds.lean`（約 115 行）　依賴：`TrigIneq`（第 67 章）　新增公理：無（檔頭註明「本層零公理」，用到的是均值定理所需的完備性）

## 本章重點

本庫的 `π` 是抽象定義的（`cos` 第一個正零點的兩倍），定義本身不告訴你 `π` 大約是多少。本章證明了具體的數值範圍：

- `three_lt_pi`：`3 < π`。
- `pi_lt`：`5π < 16`，也就是 `π < 3.2`。

手法是把 `sin`、`cos` 夾在 Taylor 多項式之間（`sin_ge3`、`cos_le4`、`sin_le5`、`cos_ge6`），每一個不等式都用「導數非負 ⇒ 函數遞增」從前一個推出來，像爬樓梯一樣一階一階往上。最後算出 `cos 1.5 > 0`、`cos 1.6 < 0`，於是 `1.5 < π/2 < 1.6`。下一章第 182 章（`SinLimit`）會用到這些估計。

## 數學背景

### 本庫的 `π` 是怎麼定義的

第 65 章（`Pi`）定義 `halfPi` 為 `cos` 在正數上的第一個零點，`pi = halfPi + halfPi`。並且證明了：`[0, halfPi)` 上 `cos > 0`（`cos_pos_of_lt_halfPi`）。所以只要找到

- 某個 `y` 使 `cos y > 0` 且 `y` 不可能超過 `π/2`，就得到 `y < π/2`；
- 某個 `x` 使 `cos x < 0`，就知道 `π/2 < x`（否則 `x` 在 `[0, π/2]` 內，`cos x ≥ 0`）。

### Taylor 夾擠

`sin x = x − x³/6 + x⁵/120 − ⋯`、`cos x = 1 − x²/2 + x⁴/24 − x⁶/720 + ⋯`。對 `x ≥ 0`，這些部分和輪流是上界、下界：

| 不等式（乘去分母） | 意思 |
|---|---|
| `2(1 − cos x) ≤ x²` | `cos x ≥ 1 − x²/2`（第 67 章已證） |
| `6 sin x ≥ 6x − x³` | `sin x ≥ x − x³/6` |
| `24 cos x ≤ 24 − 12x² + x⁴` | `cos x ≤ 1 − x²/2 + x⁴/24` |
| `120 sin x ≤ 120x − 20x³ + x⁵` | `sin x ≤ x − x³/6 + x⁵/120` |
| `720 cos x ≥ 720 − 360x² + 30x⁴ − x⁶` | `cos x ≥ 1 − x²/2 + x⁴/24 − x⁶/720` |

### 爬樓梯：用導數一階一階推

以第二列為例。令 `g(t) = 6 sin t − 6t + t³`，則 `g(0) = 0`，且

`g'(t) = 6 cos t − 6 + 3t² = 3·(t² − 2(1 − cos t)) ≥ 0`（用第一列）。

導數非負所以 `g` 遞增，`g(x) ≥ g(0) = 0`，就是 `6 sin x ≥ 6x − x³`。

下一列的 `g'` 恰好是上一列不等式的倍數，所以每一列都靠前一列推出。這就是第 67 章 `ge_of_deriv_nonneg` 的用途：

```lean
theorem ge_of_deriv_nonneg {g g' : Real → Real} (hd : ∀ t, HasDerivAt g t (g' t)) (hp : ∀ t, 0 ≤ t → 0 ≤ g' t)
    {x : Real} (hx : 0 ≤ x) : g 0 ≤ g x :=
```

### 數值檢查

- `x = 1.5`：`720 − 360·2.25 + 30·5.0625 − 11.390625 ≈ 50.48 > 0`，所以 `cos 1.5 > 0`。
- `x = 1.6`：`24 − 12·2.56 + 6.5536 = −0.1664 < 0`，所以 `cos 1.6 < 0`。

於是 `1.5 < π/2 < 1.6`，即 `3 < π < 3.2`。

## 定義與符號

本章沒有新定義。用到：

- `halfPi`、`pi = halfPi + halfPi`（第 65 章）。
- `HasDerivAt f t f'`：實函數 `f` 在 `t` 的導數是 `f'`。
- 求導規則 `deriv_add`、`deriv_sub`、`deriv_const_mul`、`deriv_mul`、`deriv_id`、`deriv_const`、`deriv_sin`、`deriv_cos`（前面章節的微分模組）。

本章另外補了一個小工具：

```lean
theorem deriv_mul_id {f : Real → Real} {t f' : Real} (h : HasDerivAt f t f') :
    HasDerivAt (fun s => f s * s) t (f' * t + f t) :=
  deriv_eq_of (deriv_mul h (deriv_id t)) (by grind)
```

意思是：`f(s)·s` 的導數是 `f'·t + f(t)`（乘法法則的特例）。把它套 `k` 次在 `deriv_id` 上，就能求出 `t·t·⋯·t` 這種單項式的導數，例如 `deriv_mul_id (deriv_mul_id (deriv_id t))` 是 `t·t·t` 的導數。`deriv_eq_of` 的意思是「導數值換成相等的另一種寫法」，第二個參數是兩種寫法相等的證明（交給 `grind`）。

## 招牌定理精講

### 定理：`sin_ge3`（爬樓梯的第一階，其他三階同理）

- **Lean 敘述**：

```lean
theorem sin_ge3 {x : Real} (hx : 0 ≤ x) : 6 * x - x * x * x ≤ 6 * sin x := by
```

- **白話翻譯**：`x ≥ 0` 時，`6x − x³ ≤ 6 sin x`，即 `sin x ≥ x − x³/6`。

- **證明思路**：`g(t) = 6 sin t − 6t + t³` 的導數 `≥ 0`（用 `2(1 − cos t) ≤ t²`），所以 `g(x) ≥ g(0) = 0`。

- **Lean 證明逐段解說**：

```lean
  have := ge_of_deriv_nonneg (g := fun t => 6 * sin t - 6 * t + t * t * t)
    (fun t => deriv_add (deriv_sub (deriv_const_mul 6 (deriv_sin t)) (deriv_const_mul 6 (deriv_id t)))
      (deriv_mul_id (deriv_mul_id (deriv_id t))))
    (fun t _ => by have := one_sub_cos_le t; grind) hx
  simp only [sin_zero, mul_zero] at this; grind
```

- 第一個參數 `(g := …)` 指定要看的函數。
- 第二個參數是導數證明，結構和 `g` 的算式一模一樣：`deriv_add`（加法）裡面包 `deriv_sub`（減法），再往下是 `deriv_const_mul 6 (deriv_sin t)`（`6 sin t` 的導數）等。注意這裡沒有寫出 `g'` 長什麼樣子——Lean 從這串求導規則自動算出 `g'`（形如 `6·cos t − 6·1 + ((1·t + t)·t + t·t)`）。
- 第三個參數要證 `g' ≥ 0`：引入 `2(1 − cos t) ≤ t²` 後，`grind` 把它當成線性不等式處理（`cos t`、`t·t` 視為未知數）。
- 得到 `g 0 ≤ g x` 後，`simp only [sin_zero, mul_zero]` 把 `g 0` 化簡（`sin 0 = 0`、`a·0 = 0`），最後 `grind` 移項。

`cos_le4`、`sin_le5`、`cos_ge6` 的證明完全同一個模式，只是第三個參數分別用 `sin_ge3`、`cos_le4`、`sin_le5`：

```lean
    (fun t ht => by have := sin_ge3 ht; grind) hx    -- cos_le4 內
    (fun t ht => by have := cos_le4 ht; grind) hx    -- sin_le5 內
    (fun t ht => by have := sin_le5 ht; grind) hx    -- cos_ge6 內
```

### 定理：`three_lt_pi`

- **Lean 敘述**：

```lean
theorem three_lt_pi : 3 < pi := by
```

- **白話翻譯**：`π > 3`。

- **證明思路**：取 `y = 3/2`。由 `cos_ge6`，`cos y > 0`。若 `y ≥ π/2`，因為 `π/2 > 1`，`y ≤ π/2 + π` 也成立，由 `cos_nonpos_of` 得 `cos y ≤ 0`，矛盾。所以 `y < π/2`，`π = 2·(π/2) > 3`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨y, hy⟩ : ∃ y : Real, 2 * y = 3 :=
    ⟨3 * inv 2, by rw [CommRing.mul_comm, mul_assoc, inv_mul_cancel (2 : Real) (fun e => (natCast_pos 2 (by decide)).2 e.symm), mul_one]⟩
```

本庫的實數沒有小數字面值 `1.5`，所以用「存在 `y` 使 `2y = 3`」來引入它。證據是 `y = 3·(1/2)`，驗證 `2·(3·(1/2)) = 3` 需要 `2 ≠ 0`（由 `natCast_pos 2` 得到）。

```lean
  have hy0 : 0 ≤ y := by grind
  have p2 : (2 * y) * (2 * y) = 3 * 3 := by rw [hy]
  have p4 : (2 * y) * (2 * y) * (2 * y) * (2 * y) = 3 * 3 * 3 * 3 := by rw [hy]
  have p6 : (2 * y) * (2 * y) * (2 * y) * (2 * y) * (2 * y) * (2 * y) = 3 * 3 * 3 * 3 * 3 * 3 := by rw [hy]
  have hc := cos_ge6 hy0
```

這是一個巧妙的技巧：`grind` 擅長線性算術，但不擅長非線性。`p2`、`p4`、`p6` 告訴它 `4y² = 9`、`16y⁴ = 81`、`64y⁶ = 729`。`grind` 會把多項式展開成標準形，把 `y·y`、`y·y·y·y`、`y⁶` 這些單項式當成獨立未知數，於是從這三條等式就能「解出」各次方的數值，再代入 `hc` 判斷 `cos y > 0`。

```lean
  have hlt : y < halfPi := by
    by_cases h : y < halfPi
    · exact h
    · have := cos_nonpos_of (y := y) (by grind) (by have := one_lt_halfPi; unfold pi; grind); grind
  unfold pi; grind
```

反證 `y < π/2`：若不然，`cos_nonpos_of` 給 `cos y ≤ 0`，和 `hc` 相加矛盾。最後展開 `pi` 的定義，`2·halfPi > 2y = 3`。

### 定理：`pi_lt`

- **Lean 敘述**：

```lean
theorem pi_lt : 5 * pi < 16 := by
```

- **白話翻譯**：`5π < 16`，即 `π < 3.2`。

- **證明思路**：取 `x = 8/5 = 1.6`。由 `cos_le4`，`cos x < 0`。若 `π/2 ≥ x`：等號時 `cos(π/2) = 0` 矛盾；嚴格時 `x ∈ [0, π/2)`，`cos x > 0` 矛盾。所以 `π/2 < 1.6`，`5π = 10·(π/2) < 16`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨x, hx⟩ : ∃ x : Real, 5 * x = 8 := ⟨8 * inv 5, by …⟩
  have hx0 : 0 ≤ x := by grind
  have p2 : (5 * x) * (5 * x) = 8 * 8 := by rw [hx]
  have p4 : (5 * x) * (5 * x) * (5 * x) * (5 * x) = 8 * 8 * 8 * 8 := by rw [hx]
  have hc := cos_le4 hx0
  have hlt : halfPi < x := by
    by_cases h : halfPi < x
    · exact h
    · by_cases e : halfPi = x
      · have := cos_halfPi; rw [e] at this; grind
      · have := cos_pos_of_lt_halfPi hx0 ⟨by grind, fun h' => e h'.symm⟩; grind
  unfold pi; grind
```

結構與 `three_lt_pi` 對稱：這次只需要四次多項式，所以只準備 `p2`、`p4`。`⟨by grind, fun h' => e h'.symm⟩` 組出嚴格不等式 `x < halfPi`（本庫的 `<` 是「`≤` 且 `≠`」）。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `deriv_mul_id` | `f(s)·s` 的導數是 `f'·t + f(t)` | 乘法法則 `deriv_mul` 配 `deriv_id` |
| `cos_le4` | `24 cos x ≤ 24 − 12x² + x⁴`（`x ≥ 0`） | 導數非負，導數條件用 `sin_ge3` |
| `sin_le5` | `120 sin x ≤ 120x − 20x³ + x⁵`（`x ≥ 0`） | 導數非負，導數條件用 `cos_le4` |
| `cos_ge6` | `720 − 360x² + 30x⁴ − x⁶ ≤ 720 cos x`（`x ≥ 0`） | 導數非負，導數條件用 `sin_le5` |
| `one_lt_halfPi` | `1 < π/2` | 反證：若 `π/2 ≤ 1`，由 `2(1 − cos(π/2)) ≤ (π/2)²` 得 `2 ≤ (π/2)² ≤ 1`，矛盾 |
| `cos_nonpos_of` | `π/2 ≤ y ≤ π/2 + π` ⇒ `cos y ≤ 0` | `cos(π/2 + s) = −sin s`，而 `s ∈ [0, π]` 時 `sin s ≥ 0` |

## 本章值得注意的 Lean 寫法

- **用求導規則「拼」出導數**：`deriv_add (deriv_sub …) (deriv_mul_id …)` 的巢狀結構完全對應被微分算式的結構。不需要手寫 `g'`，Lean 會從證明項推斷出來（`g'` 是隱含參數）。
- **`(g := fun t => …)`**：明確指定 `ge_of_deriv_nonneg` 的隱含參數 `g`，否則 Lean 無法從結論 `g 0 ≤ g x` 猜出 `g`。
- **引入具體數字的寫法**：`obtain ⟨y, hy⟩ : ∃ y : Real, 2 * y = 3 := ⟨3 * inv 2, …⟩`。本庫的實數只有整數字面值，分數要這樣「間接」引入。
- **讓 `grind` 處理多項式數值**：先準備 `(2y)²`、`(2y)⁴`、`(2y)⁶` 的值，`grind` 會把單項式當作原子做線性推理。
- **`by decide`**：證明 `0 < 2`（自然數）這類可以直接計算判定的命題。
- **`unfold pi`**：展開 `pi` 的定義，讓 `grind` 看到 `pi = halfPi + halfPi`。

## 小結

本章用四階「導數非負 ⇒ 遞增」的樓梯，把 `sin`、`cos` 夾在 Taylor 多項式之間，再代入 `1.5` 與 `1.6` 得到 `3 < π < 3.2`。這是抽象定義的 `π` 第一次有了具體數值。第 182 章（`SinLimit`）`import Minilib.PiBounds`，會用到這裡的 `sin_ge3` 等估計。
