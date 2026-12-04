# 第 179 章　RootsOfUnity：單位根

> 原始檔：`Minilib/RootsOfUnity.lean`（約 104 行）　依賴：`Polar`（第 66 章）　新增公理：無（檔頭註明「本層零公理」）

## 本章重點

**`n` 次單位根**（n-th root of unity）是滿足 `zⁿ = 1` 的複數。本章證明了兩件事：

1. `ω_k = cis(2πk/n)` 確實是 `n` 次單位根（`root_of_unity`），其中 `cis θ = cos θ + i·sin θ`。
2. 當 `k = 0, 1, …, n−1` 時，這 `n` 個數**兩兩不同**（`roots_distinct`）。

第 2 點的關鍵是 **`cis` 在 `[0, 2π)` 上是單射**（`cis_injOn`）：不同角度給出不同點。為此本章順便證了 `sin` 在 `(0, π)` 上為正（`sin_pos_of_lt_pi`）。下一章（第 180 章 `RootsSum`）會用到這些結果證明「單位根之和為 0」。

## 數學背景

### 單位根是什麼

在複數平面上，`cis θ` 是單位圓上角度為 `θ` 的點。**De Moivre 公式**說 `(cis θ)ⁿ = cis(nθ)`——乘方就是把角度乘 `n` 倍。所以

`(cis(2πk/n))ⁿ = cis(2πk) = 1`，

因為轉了 `k` 整圈回到起點。這 `n` 個點把單位圓平均分成 `n` 等分，例如 `n = 4` 時是 `1, i, −1, −i`。

### 為什麼兩兩不同

角度 `2πk/n`（`0 ≤ k < n`）都落在 `[0, 2π)` 裡，而且彼此不同。只要知道 `cis` 在 `[0, 2π)` 上單射，對應的點就不同。

單射的證明：若 `cis x = cis y`（`0 ≤ x ≤ y < 2π`），因為 `cis(x + d) = cis x · cis d`，消去 `cis x ≠ 0` 得 `cis(y − x) = 1`，也就是 `cos d = 1`、`sin d = 0`，其中 `d = y − x ∈ [0, 2π)`。逐段檢查：
- `0 < d < π`：`sin d > 0`，矛盾。
- `d = π`：`cos π = −1 ≠ 1`，矛盾。
- `π < d < 2π`：`sin d = −sin(d − π) < 0`，矛盾。

所以只剩 `d = 0`。

### `sin` 在 `(0, π)` 為正

本庫的 `π` 定義為 `halfPi + halfPi`，而 `halfPi` 是 `cos` 的第一個正零點（第 65 章 `Pi`）。在 `[0, π/2]` 上 `cos > 0`，所以 `sin` 嚴格遞增，從 `sin 0 = 0` 開始，因此 `(0, π/2]` 上 `sin > 0`。在 `(π/2, π)` 上用 `sin x = cos(x − π/2)`，而 `x − π/2 ∈ (0, π/2)`，`cos > 0`。

## 定義與符號

本章沒有新定義，沿用：

- `cis y = ⟨cos y, sin y⟩`（第 64 章 `CExp`）。
- `pi = halfPi + halfPi`；`pi + pi` 就是 `2π`。
- `npow z n`：`z` 的 `n` 次方。
- `natCast k`：把自然數 `k` 轉成實數。
- `Field.inv x`：`1/x`。所以 `natCast k * (pi + pi) * Field.inv (natCast n)` 就是 `2πk/n`。

## 招牌定理精講

### 定理：`root_of_unity`

- **Lean 敘述**：

```lean
theorem root_of_unity {n : Nat} (hn : 0 < n) (k : Nat) :
    npow (cis (natCast k * (pi + pi) * Field.inv (natCast n))) n = 1 := by
```

- **白話翻譯**：`n > 0`，`k` 是任意自然數，則 `(cis(2πk/n))ⁿ = 1`。

- **證明思路**：De Moivre 把 `n` 次方換成 `cis(n · 2πk/n) = cis(2πk)`，再用 `cis(2πk) = 1`。

- **Lean 證明逐段解說**：

```lean
  have hk := Field.mul_inv_cancel _ (Ne.symm (natCast_pos n hn).right)
  rw [← de_moivre, show natCast n * (natCast k * (pi + pi) * Field.inv (natCast n)) = natCast k * (pi + pi) by
    grind, cis_nat_mul_two_pi]
```

- `hk`：`n · (1/n) = 1`。`natCast_pos n hn` 給 `0 < (n : Real)`，`.right` 取出「`0 ≠ n`」那半，`Ne.symm` 翻成 `n ≠ 0`。
- `rw [← de_moivre]`：`de_moivre y n : cis (n * y) = npow (cis y) n`，反向改寫把 `npow (cis …) n` 換成 `cis (n * …)`。
- `show … by grind`：證明 `n·(2πk/n) = 2πk`（`grind` 利用 `hk`）並改寫。
- `cis_nat_mul_two_pi`：本章第一個引理，`cis(2πk) = 1`。

輔助引理 `cis_nat_mul_two_pi` 本身用「模式匹配式遞迴」證明：

```lean
theorem cis_nat_mul_two_pi : ∀ k : Nat, cis (natCast k * (pi + pi)) = 1
  | 0 => by show cis ((0 : Real) * (pi + pi)) = 1; rw [show (0 : Real) * (pi + pi) = 0 by grind, cis_zero]
  | k + 1 => by
    rw [show natCast (k + 1) * (pi + pi) = natCast k * (pi + pi) + (pi + pi) by
      show (natCast k + 1) * (pi + pi) = _; grind, cis_add_two_pi, cis_nat_mul_two_pi k]
```

`| 0 => …` 和 `| k + 1 => …` 分別處理基底與遞迴情況，等同數學歸納法；`cis_nat_mul_two_pi k` 在右邊遞迴呼叫自己，就是歸納假設。`cis_add_two_pi` 說 `cis(x + 2π) = cis x`。

### 定理：`cis_injOn`

- **Lean 敘述**：

```lean
theorem cis_injOn {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a < pi + pi) (hb' : b < pi + pi)
    (h : cis a = cis b) : a = b := by
```

- **白話翻譯**：`a`、`b` 都在 `[0, 2π)` 裡，且 `cis a = cis b`，則 `a = b`。

- **證明思路**：先對 `x ≤ y` 的情況證明（`key`），再用 `le_total`（`a ≤ b` 或 `b ≤ a`）處理兩種順序。`key` 的證法是消去 `cis x` 得 `cis(y − x) = 1`，再用 `eq_zero_of_cis_eq_one`。

- **Lean 證明逐段解說**：

```lean
  have key : ∀ x y : Real, 0 ≤ x → x ≤ y → y < pi + pi → cis x = cis y → x = y := fun x y hx hxy hy hcis => by
    have e := cis_add x (y - x)
    rw [show x + (y - x) = y by grind, ← hcis] at e
    have hx0 : cis x ≠ 0 := fun e0 => by have := abs_cis x; rw [e0, abs_zero] at this; grind
    have h1 : cis (y - x) = 1 := (Field.mul_left_cancel _ hx0 _ _ (by rw [← e]; grind)).symm
    have := eq_zero_of_cis_eq_one (by grind) (by grind) h1; grind
```

- `e`：`cis(x + (y − x)) = cis x · cis(y − x)`，改寫後成為 `cis x = cis x · cis(y − x)`。
- `hx0`：`|cis x| = 1`，所以 `cis x ≠ 0`。
- `h1`：`Field.mul_left_cancel` 是左消去律 `c ≠ 0 ∧ c·p = c·q ⇒ p = q`，從 `cis x · 1 = cis x · cis(y − x)` 消去得 `cis(y − x) = 1`。
- 最後由 `eq_zero_of_cis_eq_one` 得 `y − x = 0`。

```lean
  rcases le_total a b with hab | hab
  · exact key a b ha hab hb' h
  · exact (key b a hb hab ha' h.symm).symm
```

分兩種大小順序套用 `key`。

### 定理：`roots_distinct`

- **Lean 敘述**：

```lean
theorem roots_distinct {n k l : Nat} (hk : k < n) (hl : l < n) (hkl : k ≠ l) :
    cis (natCast k * (pi + pi) * Field.inv (natCast n)) ≠ cis (natCast l * (pi + pi) * Field.inv (natCast n)) := by
```

- **白話翻譯**：`k`、`l` 都小於 `n` 且不相等，則 `cis(2πk/n) ≠ cis(2πl/n)`。

- **證明思路**：反證。兩角度都在 `[0, 2π)`（因為 `k < n`），由 `cis_injOn` 得 `2πk/n = 2πl/n`，兩邊乘 `n` 再除以 `2π` 得 `k = l`，矛盾。

- **Lean 證明逐段解說**：

```lean
  intro h
  -- …（省略：hn : 0 < n、hni : n · (1/n) = 1、hτ : 0 < 2π）
  have hrange : ∀ m : Nat, m < n → 0 ≤ natCast m * (pi + pi) * Field.inv (natCast n) ∧
      natCast m * (pi + pi) * Field.inv (natCast n) < pi + pi := fun m hm => by
    -- …（m < n ⇒ m·2π·(1/n) < n·2π·(1/n) = 2π）
  have := cis_injOn (hrange k hk).1 (hrange l hl).1 (hrange k hk).2 (hrange l hl).2 h
```

`intro h` 把 `≠`（也就是「`=` 推出 `False`」）的前提引入。`hrange` 確認兩個角度都落在 `[0, 2π)`，然後套用單射性。

```lean
  have e : natCast k * (pi + pi) = natCast l * (pi + pi) := by
    have h2 : natCast k * (pi + pi) * Field.inv (natCast n) * natCast n
        = natCast l * (pi + pi) * Field.inv (natCast n) * natCast n := by rw [this]
    grind
  have e2 : natCast k = natCast l :=
    Field.mul_left_cancel (pi + pi) (Ne.symm hτ.right) (natCast k) (natCast l) (by grind)
  exact hkl (natCast_inj e2)
```

先兩邊乘 `n`（`h2`，`grind` 用 `hni` 化簡），再消去 `2π`，最後 `natCast_inj` 說「轉成實數後相等 ⇒ 自然數本身相等」，與 `hkl` 矛盾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `cis_nat_mul_two_pi` | `cis(2πk) = 1`（`k` 為自然數） | 對 `k` 遞迴，每次用 `cis(x + 2π) = cis x` |
| `sin_pos_of_lt_pi` | `0 < x < π` ⇒ `sin x > 0` | `x ≤ π/2` 用 `sin` 嚴格遞增；`x > π/2` 用 `sin x = cos(x − π/2) > 0` |
| `eq_zero_of_cis_eq_one` | `cis d = 1` 且 `0 ≤ d < 2π` ⇒ `d = 0` | 反證，分 `d < π`、`d = π`、`d > π` 三種情況，分別與 `sin`、`cos` 的符號矛盾 |

## 本章值得注意的 Lean 寫法

- **模式匹配證明 `| 0 => … | k + 1 => …`**：定理本身寫成遞迴函式，Lean 會自動檢查遞迴會終止，這等價於數學歸納法。
- **`congrArg Complex.re h`**：由 `cis d = 1` 取實部兩邊，得到 `cos d = 1`（因為 `cis d` 的實部定義上就是 `cos d`）。
- **`refine by_contra fun hne => ?_`**：反證法，假設 `d ≠ 0`（`hne`），目標變成 `False`。
- **`by_cases h : P`**：分 `P` 成立、不成立兩種情況。
- **`rwa [...] at this`**：`rw` 之後立刻用 `this` 收尾（`rw` + `assumption`）。
- **`(natCast_pos n hn).right`**：`0 < x` 在本庫是 `0 ≤ x ∧ 0 ≠ x`，`.right` 取出第二部分（定義在第 4 章 `Order`）。
- **`le_total a b`**：全序性，`a ≤ b ∨ b ≤ a`，常用來「不失一般性，假設 `a ≤ b`」。

## 小結

本章用 De Moivre 公式證明 `cis(2πk/n)` 是 `n` 次單位根，並靠 `sin`、`cos` 在 `[0, 2π)` 各段的符號證明 `cis` 在這個區間單射，從而 `n` 個單位根兩兩不同。下一章第 180 章（`RootsSum`）直接引用 `root_of_unity` 與 `roots_distinct`，證明所有 `n` 次單位根的和為 0。
