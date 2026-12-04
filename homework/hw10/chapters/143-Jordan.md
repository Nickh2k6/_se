# 第 143 章　Jordan：Jordan 不等式

> 原始檔：`Minilib/Jordan.lean`（約 51 行）　依賴：`TrigIneq`（第 67 章）、`Convex`（第 55 章）　新增公理：無

## 本章重點

這一章只證明一件事：**Jordan 不等式**——當 `0 ≤ x ≤ π/2` 時，`sin x ≥ (2/π)·x`。在 Lean 裡寫成等價的形式 `x ≤ (π/2)·sin x`（定理 `jordan`）。

證明的關鍵是「凸性」：先證明 `−sin` 在 `[0, π/2]` 上是凸函數（`neg_sin_convex`），再把 `x` 寫成兩個端點 `0` 與 `π/2` 的加權平均，套用凸函數的定義就得到結論。整個檔案只有兩個定理，但它是第 144 章（`Basel`，證明 `∑ 1/n² = π²/6`）需要的一塊重要磚頭：在那裡要用 Jordan 不等式把 `sin` 從下方夾住。

## 數學背景

### Jordan 不等式在說什麼

畫出 `y = sin x` 在 `[0, π/2]` 上的圖形：它從 `(0, 0)` 出發，往上彎，到 `(π/2, 1)` 結束。連接這兩個端點的直線是 `y = (2/π)·x`。Jordan 不等式說：**在這段區間上，sin 的圖形永遠在這條弦（chord，連接曲線上兩點的線段）的上方**。

小例子：`x = π/6` 時，`sin x = 1/2`，而 `(2/π)·(π/6) = 1/3`，確實 `1/2 ≥ 1/3`。

### 為什麼和「凸」有關

**凸函數**（convex function）的直覺定義：函數圖形上任兩點連成的弦，都在圖形的**上方**（或貼著）。用式子寫：對 `0 < t < 1`，

```
f(t·x + (1−t)·y) ≤ t·f(x) + (1−t)·f(y)
```

左邊是「在 x、y 之間某點的函數值」，右邊是「弦在同一位置的高度」。

`sin` 在 `[0, π/2]` 上是往下彎的（凹，concave），所以弦在圖形**下方**；把它整個乘上 −1，`−sin` 就變成凸函數，弦在圖形上方。這正好是 Jordan 不等式的內容（只是正負號反過來）。

### 怎麼知道 `−sin` 是凸的

微積分學過：**二階導數 ≥ 0 的函數是凸的**。`(−sin)' = −cos`，`(−sin)'' = sin`，而 `sin t ≥ 0` 在 `[0, π]` 上成立，所以 `−sin` 在 `[0, π/2]` 上凸。這個「二階導數判別法」在第 55 章（`Convex`）已經證好了，叫做 `convex_of_deriv2_nonneg`。

### 紙筆證明

設 `0 < x < π/2`（端點情形直接檢查）。令 `u = x / (π/2)`，則 `0 < u < 1`，而且

```
x = (1−u)·0 + u·(π/2)
```

套用 `−sin` 的凸性（取 `t = 1 − u`、兩端點 `0` 與 `π/2`）：

```
−sin x ≤ (1−u)·(−sin 0) + u·(−sin(π/2)) = −u
```

所以 `sin x ≥ u = x/(π/2)`，兩邊乘 `π/2` 就是 `x ≤ (π/2)·sin x`。

## 定義與符號

本章沒有新定義，沿用：

- `ConvexOn f a b`（第 55 章）：`f` 在 `[a, b]` 上凸。原始定義是

  ```lean
  def ConvexOn (f : Real → Real) (a b : Real) : Prop :=
    ∀ x y t, a ≤ x → x < y → y ≤ b → 0 < t → t < 1 →
      f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y
  ```

  注意它要求 `x < y`、`0 < t < 1` 都是**嚴格**不等式。
- `halfPi`（π/2）與 `pi`（定義為 `halfPi + halfPi`），來自 `Pi` 模組。本庫的 π 是先定義「cos 的第一個零點」為 `halfPi`，再加倍得到 `pi`。
- `sin`、`cos` 與它們的導數 `deriv_sin`、`deriv_cos`。
- `HasDerivAt f a f'`：`f` 在 `a` 點的導數是 `f'`（用 ε-δ 極限定義）。

## 招牌定理精講

### 定理：`Minilib.Trig.neg_sin_convex`

- **Lean 敘述**：

  ```lean
  theorem neg_sin_convex : ConvexOn (fun t => -sin t) 0 halfPi :=
  ```

- **白話翻譯**：函數 `t ↦ −sin t` 在區間 `[0, π/2]` 上是凸函數。
- **證明思路**：用二階導數判別法。需要四件事：(1) `−sin` 連續；(2) 它的導數是 `−cos`；(3) `−cos` 的導數是 `sin`；(4) `sin ≥ 0` 在區間內成立。
- **Lean 證明逐段解說**：

  ```lean
    convex_of_deriv2_nonneg (f' := fun t => -cos t) (f'' := sin)
      (fun t _ _ => continuousAt_of_deriv (deriv_neg (deriv_sin t)))
      (fun t _ _ => deriv_neg (deriv_sin t))
      (fun t _ _ => deriv_eq_of (deriv_neg (deriv_cos t)) (by grind))
      (fun t h1 h2 => sin_nonneg_of_le_pi (le_of_lt h1) (by unfold pi; have := halfPi_pos; grind))
  ```

  這是一個「項模式」（term mode）的證明：不寫 `by`，直接把 `convex_of_deriv2_nonneg` 套上四個引數。
  - `(f' := fun t => -cos t) (f'' := sin)`：用**具名引數**語法明確告訴 Lean 一階、二階導數各是什麼，免得它猜不出來。
  - 第一個引數（連續性）：「有導數 ⇒ 連續」（`continuousAt_of_deriv`），而導數來自 `deriv_neg (deriv_sin t)`：`sin` 的導數是 `cos`，取負號後 `−sin` 的導數是 `−cos`。
  - 第二個引數：同上，就是一階導數本身。
  - 第三個引數：`cos` 的導數是 `−sin`，所以 `−cos` 的導數是 `−(−sin t)`；`deriv_eq_of` 用來把導數值改寫成相等的式子，`by grind` 證明 `−(−sin t) = sin t`。
  - 第四個引數：`0 < t < π/2` 時 `sin t ≥ 0`。`sin_nonneg_of_le_pi` 需要 `0 ≤ t` 與 `t ≤ pi`；後者用 `unfold pi`（把 `pi` 展開成 `halfPi + halfPi`）加上 `halfPi_pos`，再交給 `grind` 做線性不等式推理。
  - `fun t _ _ => …` 中的 `_` 代表「這兩個假設（`a < t`、`t < b`）用不到，不取名字」。

### 定理：`Minilib.Trig.jordan`

- **Lean 敘述**：

  ```lean
  /-- **Jordan 不等式** `x ≤ (π/2)·sin x`（`0 ≤ x ≤ π/2`）。 -/
  theorem jordan {x : Real} (h0 : 0 ≤ x) (h1 : x ≤ halfPi) : x ≤ halfPi * sin x := by
  ```

- **白話翻譯**：對任意實數 `x`，若 `0 ≤ x`（`h0`）且 `x ≤ π/2`（`h1`），則 `x ≤ (π/2)·sin x`，也就是 `sin x ≥ (2/π)·x`。
- **證明思路**：先處理兩個端點 `x = 0`、`x = π/2`（因為 `ConvexOn` 要求嚴格不等式），其餘情形令 `u = x/(π/2)`，套凸性。
- **Lean 證明逐段解說**：

  第一段：處理端點。

  ```lean
    have hp := halfPi_pos
    by_cases hx0 : x = 0
    · subst hx0; rw [sin_zero, mul_zero]; exact le_refl 0
    by_cases hx1 : x = halfPi
    · subst hx1; rw [sin_halfPi, mul_one]; exact le_refl _
  ```

  `by_cases` 把證明拆成「`x = 0`」與「`x ≠ 0`」兩種情形。`subst hx0` 把目標裡的 `x` 全換成 `0`，目標變成 `0 ≤ halfPi * sin 0`，用 `sin_zero`、`mul_zero` 化成 `0 ≤ 0`。`x = π/2` 的情形同理，用 `sin_halfPi`（`sin(π/2) = 1`）。

  第二段：定義 `u = x · (π/2)⁻¹` 並證明 `0 < u < 1`。

  ```lean
    have ip : halfPi * inv halfPi = 1 := mul_inv_cancel _ (fun e => hp.2 e.symm)
    obtain ⟨u, hu⟩ : ∃ u, u = x * inv halfPi := ⟨_, rfl⟩
    have hu0 : 0 < u := by rw [hu]; exact mul_pos ⟨h0, fun e => hx0 e.symm⟩ (inv_pos hp)
    have hxu : u * halfPi = x := by rw [hu, mul_assoc, CommRing.mul_comm (inv halfPi), ip, mul_one]
    have hu1 : u < 1 := by
      by_cases h : u < 1
      · exact h
      · have := mul_le_mul_right (show 1 ≤ u by grind) (le_of_lt hp); grind
  ```

  - `ip`：`(π/2)·(π/2)⁻¹ = 1`。本庫的 `<` 定義成「`≤` 且 `≠`」（`a < b` 是 `a ≤ b ∧ a ≠ b`），所以 `hp.2` 取出 `0 ≠ halfPi`，用來說明 `halfPi ≠ 0`。
  - `obtain ⟨u, hu⟩ : ∃ u, u = x * inv halfPi := ⟨_, rfl⟩`：這是「引入一個新名字」的小技巧——先證明「存在 u 等於這個式子」，再把它拆開，得到變數 `u` 與等式 `hu`。好處是之後 `grind` 會把 `u` 當成一個獨立的數，不會被複雜的式子干擾。
  - `hu0`：正數乘正數為正。`⟨h0, fun e => hx0 e.symm⟩` 正是手工組出 `0 < x`（`0 ≤ x` 且 `0 ≠ x`）。
  - `hxu`：`u · (π/2) = x`，用乘法結合律、交換律與 `ip` 一步步改寫。
  - `hu1`：用反證的味道。若 `u ≥ 1`，則 `u·(π/2) ≥ π/2`，即 `x ≥ π/2`；配合 `x ≤ π/2` 與 `x ≠ π/2` 得到矛盾，由 `grind` 收尾。

  第三段：套用凸性。

  ```lean
    have hc := neg_sin_convex 0 halfPi (1 - u) (le_refl 0) hp (le_refl _) (by grind) (by grind)
    rw [show (1 - u) * 0 + (1 - (1 - u)) * halfPi = x by grind] at hc
    simp only [sin_zero, sin_halfPi] at hc
    have := mul_le_mul_right (show u ≤ sin x by grind) (le_of_lt hp)
    grind
  ```

  - `neg_sin_convex 0 halfPi (1 - u) …`：取 `x = 0`、`y = π/2`、`t = 1 − u`。後面五個引數依序是 `0 ≤ 0`、`0 < π/2`、`π/2 ≤ π/2`、`0 < 1 − u`、`1 − u < 1`，後兩個由 `grind` 從 `0 < u < 1` 推出。
  - 得到的 `hc` 大致是 `−sin((1−u)·0 + (1−(1−u))·(π/2)) ≤ (1−u)·(−sin 0) + (1−(1−u))·(−sin(π/2))`。`rw [show … = x by grind] at hc` 把左邊的引數化簡成 `x`（利用 `hxu`）。
  - `simp only [sin_zero, sin_halfPi] at hc`：把 `sin 0` 換成 `0`、`sin(π/2)` 換成 `1`，`hc` 實質上變成 `−sin x ≤ −u`。
  - 最後把 `u ≤ sin x` 兩邊乘以 `π/2`，得到 `u·(π/2) ≤ sin x·(π/2)`，配合 `hxu` 由 `grind` 推出目標。

## 其他定理一覽

本章只有上述兩個定理，沒有其他定理。

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `neg_sin_convex` | `−sin` 在 `[0, π/2]` 上凸 | 二階導數判別法 `convex_of_deriv2_nonneg` |
| `jordan` | `0 ≤ x ≤ π/2` 時 `x ≤ (π/2)·sin x` | 端點分開處理，其餘把 `x` 寫成 `0` 與 `π/2` 的加權平均套凸性 |

## 本章值得注意的 Lean 寫法

- **具名引數 `(f' := …)`**：呼叫函式或定理時，可以用 `(參數名 := 值)` 指定某個隱式參數（大括號 `{}` 裡的參數）的值。當 Lean 無法從其他資訊推斷出這個參數時特別有用。
- **項模式證明**：`neg_sin_convex` 的 `:=` 後面沒有 `by`，直接給出一個「證明項」。定理本身就是一個函式，把需要的證據當引數傳進去即可。
- **`fun t _ _ => …`**：用底線忽略用不到的參數。
- **`subst`**：當有假設 `h : x = 0`（一邊是變數）時，`subst h` 會把所有 `x` 換掉，並移除變數 `x`。
- **`obtain ⟨u, hu⟩ : ∃ u, u = … := ⟨_, rfl⟩`**：為複雜式子取一個新名字的慣用法。`rfl` 是「自己等於自己」的證明，`_` 讓 Lean 自己填入見證值。
- **`show P by tac`**：當場證明一個小命題 `P` 並把它當成項使用，常見於 `rw [show a = b by grind]`。
- **`… at hc`**：`rw`、`simp` 加上 `at h` 表示改寫的是假設 `h`，不是目標。
- **`hp.2`**：本庫的 `<` 是 `≤ ∧ ≠` 的結構，`.2` 取出「不相等」那一半（見第 4 章 `Order` 的 `LT` 實例）。

## 小結

本章用「二階導數判別凸性 → 凸函數的弦在圖形上方」兩步，證出 Jordan 不等式 `x ≤ (π/2)·sin x`。這是三角函數與凸性理論結合的典型例子。下一章第 144 章（`Basel`）會 `import Minilib.Jordan`，在估計 `sin` 的倒數時使用 `jordan`，最終證出著名的 `∑ 1/n² = π²/6`。
