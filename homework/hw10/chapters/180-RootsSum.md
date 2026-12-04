# 第 180 章　RootsSum：單位根之和為 0

> 原始檔：`Minilib/RootsSum.lean`（約 45 行）　依賴：`RootsOfUnity`（第 179 章）、`Binomial`（第 6 章）　新增公理：無（檔頭註明「本層零公理」）

## 本章重點

本章只做一件事：證明當 `n ≥ 2` 時，

`1 + ω + ω² + ⋯ + ωⁿ⁻¹ = 0`，其中 `ω = cis(2π/n)`。

招牌定理是 `sum_roots_of_unity`。證明用的是高中就學過的**等比級數求和**：`(1 − ω)(1 + ω + ⋯ + ωⁿ⁻¹) = 1 − ωⁿ`，而 `ωⁿ = 1`（第 179 章），所以右邊是 0；又因為 `ω ≠ 1`，可以兩邊除以 `1 − ω`。

## 數學背景

### 本原單位根

`ω = cis(2π/n)` 稱為**本原 `n` 次單位根**（primitive root of unity）：它的乘方 `1, ω, ω², …, ωⁿ⁻¹` 恰好跑遍全部 `n` 個 `n` 次單位根。例如 `n = 4` 時 `ω = i`，乘方是 `1, i, −1, −i`，加起來 `1 + i − 1 − i = 0`。

### 幾何直覺

`n` 個單位根是單位圓上的正 `n` 邊形頂點。把它們當成向量相加，由對稱性，合力必須是 0（把整個圖形轉 `2π/n` 角度後不變，但唯一轉了不變的向量是 0）。

### 代數證明

等比數列求和公式：對任意 `r`，`(1 − r)(1 + r + ⋯ + rⁿ⁻¹) = 1 − rⁿ`。代入 `r = ω`：

- `ωⁿ = 1`，所以 `(1 − ω)·S = 0`。
- `n ≥ 2` 時 `ω ≠ 1`（`ω` 和 `1 = cis 0` 是兩個不同的單位根），所以 `1 − ω ≠ 0`。
- 兩邊乘 `1/(1 − ω)`，得 `S = 0`。

注意 `n = 1` 時 `ω = 1`，和是 `1 ≠ 0`，所以條件 `n ≥ 2` 是必要的。

## 定義與符號

本章唯一的新定義：

```lean
/-- 本原 `n` 次單位根 `ω = cis(2π/n)`。 -/
noncomputable def omega (n : Nat) : Complex := cis (natCast 1 * (pi + pi) * Field.inv (natCast n))
```

- `omega n` 就是 `cis(1·2π/n)`。寫成 `natCast 1 * …` 而不是直接 `(pi + pi) * …`，是為了和第 179 章 `root_of_unity`、`roots_distinct` 的形式 `natCast k * (pi + pi) * Field.inv (natCast n)` 完全對齊（取 `k = 1`），這樣可以直接套用那些定理。
- `noncomputable`：`cis` 牽涉到實數的 `cos`、`sin`，無法真的執行計算，所以要標記為「不可計算」（見第 1 章）。

另外沿用第 6 章（`Binomial`）的：

```lean
def sumRange (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumRange f n + f n
```

`sumRange f n = f 0 + f 1 + ⋯ + f (n−1)`；以及等比求和

```lean
theorem geom_sum (r : R) (n : Nat) :
    (1 - r) * sumRange (fun k => npow r k) n = 1 - npow r n := by
```

## 招牌定理精講

### 定理：`sum_roots_of_unity`

- **Lean 敘述**：

```lean
theorem sum_roots_of_unity {n : Nat} (hn : 2 ≤ n) :
    sumRange (fun k => npow (omega n) k) n = 0 := by
```

- **白話翻譯**：`n ≥ 2`（`hn`），則 `ω⁰ + ω¹ + ⋯ + ωⁿ⁻¹ = 0`，其中 `ω = omega n`。

- **證明思路**：等比求和 → `ωⁿ = 1` → 右邊為 0 → 消去非零因子 `1 − ω`。

- **Lean 證明逐段解說**：

```lean
  have hg := geom_sum (omega n) n
  rw [show npow (omega n) n = 1 from root_of_unity (by omega) 1, sub_self] at hg
```

`hg` 一開始是 `(1 − ω)·S = 1 − ωⁿ`。`root_of_unity (by omega) 1` 取 `k = 1`，得 `ωⁿ = 1`（`by omega` 這裡的 `omega` 是**自然數算術 tactic**，用來證 `0 < n`，和定義名稱 `omega` 純屬巧合同名）。改寫後 `1 − 1` 再用 `sub_self` 化成 `0`，於是 `hg : (1 − ω)·S = 0`。

```lean
  have hne : (1 : Complex) - omega n ≠ 0 := fun e => omega_ne_one hn (by
    have : (1 : Complex) - omega n + omega n = 0 + omega n := by rw [e]
    rw [sub_add_cancel, zero_add] at this; exact this.symm)
```

`hne`：`1 − ω ≠ 0`。假設 `1 − ω = 0`（`e`），兩邊加 `ω` 得 `1 = ω`，與 `omega_ne_one` 矛盾。

```lean
  have := congrArg (fun t => Field.inv (1 - omega n) * t) hg
  simp only [← mul_assoc, Field.inv_mul_cancel _ hne, one_mul, mul_zero] at this
  exact this
```

`congrArg (fun t => c * t) hg` 把等式兩邊同時左乘 `c = 1/(1 − ω)`，得 `c·((1 − ω)·S) = c·0`。`simp only` 依序用結合律 `← mul_assoc` 變成 `(c·(1 − ω))·S`、`Field.inv_mul_cancel` 把 `c·(1 − ω)` 化成 `1`、`one_mul` 化成 `S`、`mul_zero` 把右邊化成 `0`，正好是目標。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `omega` | 本原 `n` 次單位根 `cis(2π/n)` | 定義 |
| `omega_ne_one` | `n ≥ 2` ⇒ `ω ≠ 1` | 用 `roots_distinct` 取 `k = 1`、`l = 0`，而 `cis 0 = 1` |

`omega_ne_one` 的證明值得一看：

```lean
theorem omega_ne_one {n : Nat} (hn : 2 ≤ n) : omega n ≠ 1 := by
  have h := roots_distinct (n := n) (k := 1) (l := 0) (by omega) (by omega) (by omega)
  intro e; apply h; unfold omega at e; rw [e]
  rw [show natCast 0 * (pi + pi) * Field.inv (natCast n) = (0 : Real) by
    rw [show natCast 0 = (0 : Real) from rfl, zero_mul, zero_mul], cis_zero]
```

三個 `(by omega)` 分別證 `1 < n`、`0 < n`、`1 ≠ 0`。`apply h` 把目標轉成「`cis(2π·1/n) = cis(2π·0/n)`」，左邊用 `e` 換成 `1`，右邊角度化成 `0`、`cis 0 = 1`，兩邊相同。

## 本章值得注意的 Lean 寫法

- **`(n := n) (k := 1) (l := 0)`**：用名稱指定隱含參數的值。
- **`show P from 證明`**：在 `rw` 裡直接寫一個帶證明的等式，`show … from …` 和 `show … by …` 的差別只在於後面是證明項還是 tactic 區塊。
- **`congrArg f h`**：由 `a = b` 得到 `f a = f b`，這裡用來「兩邊同乘一個數」。
- **`simp only [規則…] at this`**：只用列出的規則化簡假設 `this`，比裸 `simp` 更可控。`← mul_assoc` 表示反方向使用結合律。
- **`apply h`**：當 `h : A → False`、目標是 `False` 時，`apply h` 把目標換成 `A`。
- **同名提醒**：`by omega` 中的 `omega` 是 Lean 內建的整數/自然數線性算術 tactic，與本章定義的 `omega n` 無關。

## 小結

本章在第 179 章的基礎上，用等比求和公式證明 `n ≥ 2` 時所有 `n` 次單位根之和為 0。整個證明只有十幾行，展示了「先準備好通用代數工具（`geom_sum`），具體結論就很短」的寫法。目前函式庫中沒有其他模組 `import Minilib.RootsSum`。
