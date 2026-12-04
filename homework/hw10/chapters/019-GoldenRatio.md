# 第 19 章　GoldenRatio：Fibonacci 相鄰項的比值趨近黃金比

> 原始檔：`Minilib/GoldenRatio.lean`（約 92 行）　依賴：`Binet`（第 16 章）、`Series`（第 18 章）　新增公理：無

## 本章重點

這一章只證一件事，但它把前面好幾章串在一起：**Fibonacci 數列相鄰兩項的比值 `Fₙ₊₂ / Fₙ₊₁` 收斂到黃金比 `φ = (1 + √5)/2`**（定理 `tendsTo_fib_ratio`）。

用到的零件：第 9 章的 Fibonacci 數 `fib`、第 15 章的平方根、第 16 章的 Binet 公式（`√5·Fₙ = φⁿ − ψⁿ`）、第 17 章的數列極限，以及第 18 章的 `sⁿ → 0`（`npow_tendsto_zero`）。中間的兩個小引理 `fib_sub_phi`（`Fₙ₊₁ − φ·Fₙ = ψⁿ`）與 `abs_psi_lt_one`（`|ψ| < 1`）是整個證明的核心。本檔沒有新增公理。

## 數學背景

### Fibonacci 與黃金比

Fibonacci 數列（第 9 章）：`F₀ = 0, F₁ = 1, Fₙ₊₂ = Fₙ + Fₙ₊₁`，也就是 `0, 1, 1, 2, 3, 5, 8, 13, 21, …`。看相鄰兩項的比值：

```
1/1 = 1,  2/1 = 2,  3/2 = 1.5,  5/3 ≈ 1.667,  8/5 = 1.6,  13/8 = 1.625,  21/13 ≈ 1.615, …
```

這些數字一大一小地擺盪，越來越靠近 `φ ≈ 1.618`。**黃金比** `φ = (1 + √5)/2` 是方程式 `x² = x + 1` 的正根；另一個根是 `ψ = (1 − √5)/2 ≈ −0.618`。

### 為什麼會收斂？

第 16 章的 **Binet 公式**說：`√5 · Fₙ = φⁿ − ψⁿ`。由它可以算出一個非常乾淨的關係：

```
Fₙ₊₁ − φ·Fₙ = ψⁿ
```

（紙筆驗證：兩邊乘 `√5`，左邊 `= (φⁿ⁺¹ − ψⁿ⁺¹) − φ(φⁿ − ψⁿ) = φψⁿ − ψⁿ⁺¹ = ψⁿ(φ − ψ) = ψⁿ·√5`。）

把 `n` 換成 `n + 1` 再除以 `Fₙ₊₁`：

```
Fₙ₊₂ / Fₙ₊₁ − φ = ψⁿ⁺¹ / Fₙ₊₁
```

所以誤差的絕對值是 `|ψ|ⁿ⁺¹ / Fₙ₊₁`。因為 `Fₙ₊₁ ≥ 1`，誤差 `≤ |ψ|ⁿ⁺¹`；而 `|ψ| ≈ 0.618 < 1`，所以 `|ψ|ⁿ⁺¹ → 0`（第 18 章：`0 ≤ s < 1` ⇒ `sⁿ → 0`）。誤差趨近 0，比值就收斂到 `φ`。

這也解釋了「一大一小地擺盪」：`ψ` 是負數，`ψⁿ⁺¹` 正負交替，所以比值一下比 `φ` 大、一下比 `φ` 小。

### `|ψ| < 1` 從哪來

需要 `2 < √5 < 3`：因為 `2² = 4 < 5 < 9 = 3²`。於是 `1 − √5` 在 `−2` 與 `−1` 之間，`ψ = (1 − √5)/2` 在 `−1` 與 `−1/2` 之間，`|ψ| < 1`。

## 定義與符號

本章沒有新定義，沿用：

- `fib : Nat → Nat`（第 9 章）：

```lean
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)
```

- `sqrt5`、`phi`、`psi`（第 16 章 `Binet`）：

```lean
noncomputable def sqrt5 : Real := sqrt 5
noncomputable def phi : Real := (1 + sqrt5) * inv 2
noncomputable def psi : Real := (1 - sqrt5) * inv 2
```

`inv 2` 就是 `1/2`；`sqrt` 是第 15 章定義的實數平方根。

- `SeqTendsTo`（第 17 章，數列極限）、`npow x n`（`x` 的 `n` 次方，第 3 章）、`natCast`（自然數放進實數，第 12 章）。

## 招牌定理精講

### 定理：`Real.fib_sub_phi`

- **Lean 敘述**：

```lean
theorem fib_sub_phi (n : Nat) : natCast (fib (n + 1)) - phi * natCast (fib n) = npow psi n := by
```

- **白話翻譯**：對每個自然數 `n`，`Fₙ₊₁ − φ·Fₙ = ψⁿ`。`natCast (fib n)` 是把自然數 `Fₙ` 當成實數。

- **證明思路**：
  1. 寫下 Binet 公式的第 `n` 與第 `n + 1` 個：`√5·Fₙ = φⁿ − ψⁿ`、`√5·Fₙ₊₁ = φⁿ⁺¹ − ψⁿ⁺¹`。
  2. 把 `φⁿ⁺¹` 寫成 `φⁿ·φ`、`ψⁿ⁺¹` 寫成 `ψⁿ·ψ`。
  3. 再用 `φ − ψ = √5`，得到 `√5·(Fₙ₊₁ − φFₙ) = √5·ψⁿ`（純粹的環恆等式運算）。
  4. 兩邊乘 `1/√5` 消掉 `√5`（需要 `√5 > 0`）。

- **Lean 證明逐段解說**：

```lean
  have h0 := binet n; have h1 := binet (n + 1)
  have hd := phi_sub_psi
  have e1 : npow phi (n + 1) = npow phi n * phi := rfl
  have e2 : npow psi (n + 1) = npow psi n * psi := rfl
  rw [e1, e2] at h1
```

第 1、2 步。`binet`（第 16 章）給出兩個公式，`phi_sub_psi` 給出 `φ − ψ = √5`。`e1`、`e2` 是 `npow` 的定義本身（`npow a (n+1) = npow a n * a`），所以用 `rfl` 就能證；接著把 `h1` 改寫成用 `φⁿ`、`ψⁿ` 表示的形式。

```lean
  have key : sqrt5 * (natCast (fib (n + 1)) - phi * natCast (fib n)) = sqrt5 * npow psi n := by grind
```

第 3 步。這一步純粹是代數：把 `h0`、`h1`、`hd` 都當作已知等式，`grind` 自動找出組合（它把 `φⁿ`、`ψⁿ`、`√5` 等都當成未知數，做環的恆等式推理）。

```lean
  have hs := sqrt5_pos
  have hi : inv sqrt5 * sqrt5 = 1 := inv_mul_cancel _ (fun e => hs.2 e.symm)
  have := congrArg (fun t => inv sqrt5 * t) key
  simp only [← mul_assoc, hi, one_mul] at this; exact this
```

第 4 步。`sqrt5_pos`（本章前面證的）給出 `√5 > 0`，因此 `√5 ≠ 0`，`(1/√5)·√5 = 1`。`congrArg f key` 的意思是「等式兩邊同時套用函式 `f`」，這裡 `f` 是「左乘 `1/√5`」。最後 `simp only` 用結合律、`hi` 和 `1·x = x` 把兩邊化簡，剛好就是目標。

### 定理：`Real.tendsTo_fib_ratio`

- **Lean 敘述**：

```lean
theorem tendsTo_fib_ratio :
    SeqTendsTo (fun n => natCast (fib (n + 2)) * inv (natCast (fib (n + 1)))) phi := by
```

- **白話翻譯**：數列 `n ↦ Fₙ₊₂ · (1/Fₙ₊₁)`，也就是 `Fₙ₊₂ / Fₙ₊₁`，收斂到 `φ`。（用 `n + 1` 當分母是為了避開 `F₀ = 0`。）

- **證明思路**：
  1. 給 `ε > 0`。因為 `|ψ| < 1`，有 `N` 使 `m ≥ N` 時 `|ψ|ᵐ < ε`。
  2. 對 `n ≥ N`，令 `b = Fₙ₊₁`，則 `b ≥ 1`。
  3. 由 `fib_sub_phi (n + 1)`：`Fₙ₊₂ − φ·b = ψⁿ⁺¹`，除以 `b` 得 `Fₙ₊₂/b − φ = ψⁿ⁺¹/b`。
  4. 取絕對值：`|ψ|ⁿ⁺¹ · (1/b) ≤ |ψ|ⁿ⁺¹ < ε`（因為 `1/b ≤ 1`）。

- **Lean 證明逐段解說**：

```lean
  intro ε hε
  have ha := abs_psi_lt_one
  obtain ⟨N, hN⟩ := npow_tendsto_zero (abs_nonneg psi) ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hN' := hN (n + 1) (by omega)
  rw [sub_zero, abs_of_nonneg (npow_nonneg (abs_nonneg psi) _)] at hN'
```

第 1 步。`npow_tendsto_zero`（第 18 章）用在 `s = |ψ|` 上，得到 `|ψ|ᵐ → 0`；取誤差 `ε` 得 `N`。選同一個 `N` 當答案。`hN'` 是第 `n + 1` 項的情形，原本寫成 `| |ψ|ⁿ⁺¹ − 0 | < ε`，改寫後變成 `|ψ|ⁿ⁺¹ < ε`（非負數的絕對值是自己）。

```lean
  obtain ⟨b, hb⟩ : ∃ b, b = natCast (fib (n + 1)) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb]; have := natCast_le_natCast (fib_succ_pos n)
    rwa [show natCast 1 = (1 : Real) from zero_add 1] at this
  have hb0 : 0 < b := by grind
  have ib : b * inv b = 1 := mul_inv_cancel b (fun e => hb0.2 e.symm)
```

第 2 步。這裡有個小技巧：`obtain ⟨b, hb⟩ : ∃ b, b = … := ⟨_, rfl⟩` 等於「給 `Fₙ₊₁` 取一個新名字 `b`，並記住 `hb : b = Fₙ₊₁`」。之後的代數運算就把 `b` 當成一個普通的實數變數，`grind` 不會被 `natCast (fib …)` 的內部結構干擾。`fib_succ_pos`（本章前面用歸納法證的）給出 `1 ≤ Fₙ₊₁`（自然數版），`natCast_le_natCast` 把它搬到實數。然後 `b > 0`，`b · (1/b) = 1`。

```lean
  have hf := fib_sub_phi (n + 1); rw [← hb] at hf
  -- `Fₙ₊₂/b − φ = ψⁿ⁺¹/b`
  have e : natCast (fib (n + 2)) * inv b - phi = npow psi (n + 1) * inv b := by
    have : phi = phi * b * inv b := by rw [mul_assoc, ib, mul_one]
    rw [← hf]; grind
```

第 3 步。`hf`：`Fₙ₊₂ − φ·b = ψⁿ⁺¹`。等式 `e` 把 `φ` 寫成 `φ·b·(1/b)`，再把 `ψⁿ⁺¹` 換回 `Fₙ₊₂ − φ·b`，剩下的就是分配律，交給 `grind`。

```lean
  show LinearOrderedField.abs (natCast (fib (n + 2)) * inv (natCast (fib (n + 1))) - phi) < ε
  rw [← hb, e, abs_mul, abs_npow', abs_of_nonneg (le_of_lt (inv_pos hb0))]
  have hib : inv b ≤ 1 := by
    have := inv_le_inv zero_lt_one hb1; rwa [LinearOrderedField.inv_one] at this
  have := mul_le_mul_right hib (npow_nonneg (abs_nonneg psi) (n + 1)); grind
```

第 4 步。`show` 把目標寫清楚；`rw` 一連串：`Fₙ₊₁` 換成 `b`、用 `e` 換掉差、`|xy| = |x||y|`、`|ψⁿ⁺¹| = |ψ|ⁿ⁺¹`（`abs_npow'`）、`|1/b| = 1/b`。目標變成 `|ψ|ⁿ⁺¹ · (1/b) < ε`。`hib`：`b ≥ 1` ⇒ `1/b ≤ 1`。再乘上 `|ψ|ⁿ⁺¹ ≥ 0` 得 `|ψ|ⁿ⁺¹·(1/b) ≤ |ψ|ⁿ⁺¹`，配合 `hN'`，由 `grind` 收尾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `sqrt5_bounds` | `2 < √5 < 3` | 分情況反證：若 `√5 ≤ 2` 則 `√5·√5 ≤ 4 < 5`；若 `√5 ≥ 3` 則 `√5·√5 ≥ 9 > 5`，都與 `√5·√5 = 5` 矛盾（`grind`） |
| `sqrt5_pos` | `√5 > 0` | 由 `2 < √5` |
| `abs_psi_lt_one` | `|ψ| < 1` | `2ψ = 1 − √5` 配合 `2 < √5 < 3`，`grind [LinearOrderedField.abs]` |
| `abs_npow'` | `|aⁿ| = |a|ⁿ` | 對 `n` 遞迴（模式匹配式證明），`abs_mul` |
| `fib_succ_pos` | `Fₙ₊₁ ≥ 1` | 對 `n` 歸納，`fib_add_two` + `omega` |

## 本章值得注意的 Lean 寫法

- **`obtain ⟨b, hb⟩ : ∃ b, b = natCast (fib (n + 1)) := ⟨_, rfl⟩`**：「替一個複雜的式子取名字」的技巧。和 `let` 不同，這樣得到的 `b` 是個「不透明」的新變數，Lean 和 `grind` 不會再去展開它，只能透過 `hb` 認識它。
- **`congrArg (fun t => inv sqrt5 * t) key`**：`congrArg f h` 從 `h : a = b` 得到 `f a = f b`，相當於紙筆的「等式兩邊同乘 `1/√5`」。
- **`simp only [← mul_assoc, hi, one_mul] at this`**：`←` 表示把引理反方向使用（這裡是把 `a * (b * c)` 改成 `(a * b) * c`）。
- **`unfold psi`**（在 `abs_psi_lt_one`）：把定義 `psi` 展開成 `(1 - sqrt5) * inv 2`，讓 `grind` 看得到內部。
- **模式匹配式證明**：`abs_npow'` 不用 `induction`，而是像寫遞迴函式一樣分 `| 0 => …` 與 `| n + 1 => …`，在第二個分支裡呼叫 `abs_npow' a n` 當歸納假設。這在 Lean 裡完全合法：證明也是函式。（第 18 章已有同樣內容的 `Series.abs_npow`，本檔另寫了一個加撇號的版本。）
- **`have := …; grind`**：本庫常見的模式——先把需要的不等式一條條丟進脈絡（不取名就叫 `this`），最後讓 `grind` 一次推完。
- **`show natCast 1 = (1 : Real) from zero_add 1`**：`natCast 1` 依定義是 `natCast 0 + 1 = 0 + 1`，所以用 `zero_add 1 : 0 + 1 = 1` 就能證明；`show … from …` 是「宣告型別並給出證明」的寫法。

## 小結

本章用 Binet 公式推出 `Fₙ₊₁ − φFₙ = ψⁿ`，再加上 `|ψ| < 1` 與 `sⁿ → 0`，證明 `Fₙ₊₂ / Fₙ₊₁ → φ`，而且順便看出誤差是 `|ψ|ⁿ⁺¹/Fₙ₊₁`，以幾何速度縮小。這是「離散數論（Fibonacci）」與「實分析（極限）」在本庫的第一次正式會合。

目前沒有其他模組 `import Minilib.GoldenRatio`，它是一個「終點」章節，展示前面工具的綜合應用。
