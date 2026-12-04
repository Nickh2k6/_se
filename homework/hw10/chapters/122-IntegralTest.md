# 第 122 章　IntegralTest：積分判別法

> 原始檔：`Minilib/IntegralTest.lean`（約 62 行）　依賴：`Integral`（第 57 章）　新增公理：無

## 本章重點

本章證明微積分課本裡的 **積分判別法（integral test）** 的核心不等式：若 `f` 在 `[0, ∞)` 上連續且非增（不會變大），則對每個 `n`，

```
f(1) + f(2) + ⋯ + f(n)  ≤  ∫₀ⁿ f(x) dx  ≤  f(0) + f(1) + ⋯ + f(n−1)
```

招牌定理是 `integral_test`（上面這個雙向不等式）與 `integral_test_summable`（推論：若 `f ≥ 0` 且所有 `∫₀ⁿ f` 有共同上界，則級數 `∑ f(k+1)` 收斂）。另外有一個小引理 `integral_self`：`∫ₐᵃ f = 0`。

本章規模很小，但第 123 章（`LebRiemann`）會用到這裡的 `integral_self`。

## 數學背景

### 積分判別法的直覺

想像函數 `f` 的圖形是一條往右下降的曲線。在 `[k, k+1]` 這一小段上：

- 因為 `f` 非增，`f` 在這段的最大值是左端點 `f(k)`，最小值是右端點 `f(k+1)`。
- 所以曲線下的面積 `∫ₖᵏ⁺¹ f` 被夾在兩個長方形面積之間：

```
f(k+1) · 1  ≤  ∫ₖᵏ⁺¹ f  ≤  f(k) · 1
```

把 `k = 0, 1, …, n−1` 這 `n` 段加起來，利用「積分對區間可加」`∫₀ⁿ f = ∫₀¹ f + ∫₁² f + ⋯`，就得到上面的雙向不等式。

畫成圖：用「右端點高度」畫的長方形（`f(k+1)`）整個躲在曲線下面；用「左端點高度」畫的長方形（`f(k)`）整個蓋住曲線。

### 為什麼叫「判別法」？

如果 `f ≥ 0`，那麼 `∑ f(k+1)` 的部分和是遞增的。不等式左半說部分和 `≤ ∫₀ⁿ f`；若積分有共同上界 `B`，部分和就有上界，由**單調收斂定理**（遞增有上界的數列必收斂，第 17 章）得知級數收斂。

例子：`f(x) = 1/(x+1)²`。`∫₀ⁿ f = 1 − 1/(n+1) ≤ 1`，所以 `∑ 1/(k+2)²` 收斂。

### 本庫的積分

`integral f a b` 是第 57 章（`Integral`）定義的**黎曼積分（Riemann integral）**：如果黎曼和數列收斂就取它的極限，否則定義為 0。對連續函數，第 57 章證明了積分存在，並提供兩個本章用到的工具：

```lean
theorem integral_bounds {f : Real → Real} {a b m M : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hm : ∀ x, a ≤ x → x ≤ b → m ≤ f x) (hM : ∀ x, a ≤ x → x ≤ b → f x ≤ M) :
    m * (b - a) ≤ integral f a b ∧ integral f a b ≤ M * (b - a) := by
```

（若 `m ≤ f ≤ M`，則積分夾在 `m(b−a)` 與 `M(b−a)` 之間。）

```lean
theorem integral_add_interval {f : Real → Real} {a b c : Real} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f a c) : integral f a c = integral f a b + integral f b c := by
```

（積分對區間可加。）

## 定義與符號

本章沒有新定義。沿用：

- `integral f a b`：黎曼積分 `∫ₐᵇ f`（第 57 章）。
- `ContinuousOn f a b`：`f` 在閉區間 `[a, b]` 的每一點連續（第 13 章 `Limits`）。
- `natCast n`：把自然數 `n` 轉成實數（第 12 章 `Real`）。
- `partialSum u n`：前 `n` 項和 `u 0 + ⋯ + u (n−1)`（第 18 章）。
- `HasSum u S`：級數收斂到 `S`。

## 招牌定理精講

### 定理：`Minilib.Integral.integral_test`

- **Lean 敘述**：

```lean
theorem integral_test {f : Real → Real} (hc : ∀ b, ContinuousOn f 0 b)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x) (n : Nat) :
    partialSum (fun k => f (natCast k + 1)) n ≤ integral f 0 (natCast n) ∧
      integral f 0 (natCast n) ≤ partialSum (fun k => f (natCast k)) n := by
```

- **白話翻譯**：
  - `hc`：對每個 `b`，`f` 在 `[0, b]` 上連續（也就是在 `[0, ∞)` 上連續）。
  - `hmono`：在 `[0, ∞)` 上非增：`0 ≤ x ≤ y ⇒ f(y) ≤ f(x)`。
  - `n`：任何自然數。
  - 結論：`∑_{k<n} f(k+1) ≤ ∫₀ⁿ f ≤ ∑_{k<n} f(k)`。

- **證明思路**：對 `n` 歸納。
  - `n = 0`：兩邊的和都是 0，中間 `∫₀⁰ f = 0`。
  - `n → n+1`：`∫₀ⁿ⁺¹ f = ∫₀ⁿ f + ∫ₙⁿ⁺¹ f`；第一項由歸納假設夾住，第二項由 `integral_bounds` 夾在 `f(n+1)` 與 `f(n)` 之間；相加即得。

- **Lean 證明逐段解說**：

**基底：**

```lean
  induction n with
  | zero =>
    show (0 : Real) ≤ integral f 0 0 ∧ integral f 0 0 ≤ 0
    rw [integral_self f 0 (hc 0)]; exact ⟨le_refl 0, le_refl 0⟩
```

- `show` 把 `partialSum … 0` 展開成 `0`、`natCast 0` 展開成 `0`（都是定義上相等）。
- `integral_self`（本章引理）把 `integral f 0 0` 改寫成 `0`，剩下 `0 ≤ 0 ∧ 0 ≤ 0`。

**歸納步驟：準備兩個工具。**

```lean
  | succ n ih =>
    have h0 := natCast_nonneg n
    have hs := integral_add_interval (f := f) (a := 0) (b := natCast n) (c := natCast n + 1) h0
      (by grind) (hc _)
```

- `h0`：`0 ≤ n`（作為實數）。
- `hs`：`∫₀ⁿ⁺¹ f = ∫₀ⁿ f + ∫ₙⁿ⁺¹ f`。

```lean
    have hseg := integral_bounds (f := f) (a := natCast n) (b := natCast n + 1)
      (m := f (natCast n + 1)) (M := f (natCast n)) (by grind)
      (fun x h1 h2 => hc (natCast n + 1) x (le_trans _ _ _ h0 h1) h2)
      (fun x h1 h2 => hmono x _ (le_trans _ _ _ h0 h1) h2)
      (fun x h1 h2 => hmono _ x h0 h1)
```

- `hseg`：在 `[n, n+1]` 上，`f(n+1) ≤ f(x) ≤ f(n)`（都由非增性 `hmono` 得到），因此 `f(n+1)·1 ≤ ∫ₙⁿ⁺¹ f ≤ f(n)·1`。
- 第四個參數是連續性：從「`f` 在 `[0, n+1]` 連續」推出「在 `[n, n+1]` 連續」。

**收尾：**

```lean
    show partialSum (fun k => f (natCast k + 1)) n + f (natCast n + 1) ≤ integral f 0 (natCast n + 1) ∧
      integral f 0 (natCast n + 1) ≤ partialSum (fun k => f (natCast k)) n + f (natCast n)
    rw [hs]; grind
```

- `show` 展開 `partialSum … (n+1) = partialSum … n + 最後一項`，以及 `natCast (n+1) = natCast n + 1`。
- 用 `hs` 改寫後，目標是「歸納假設 `ih` + `hseg`」逐項相加的結果，`grind` 自動完成（它會把 `(n + 1 − n)` 化簡成 1）。

---

### 定理：`Minilib.Integral.integral_test_summable`

- **Lean 敘述**：

```lean
theorem integral_test_summable {f : Real → Real} (hc : ∀ b, ContinuousOn f 0 b)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f x)
    {B : Real} (hB : ∀ n : Nat, integral f 0 (natCast n) ≤ B) :
    ∃ S, HasSum (fun k => f (natCast k + 1)) S := by
```

- **白話翻譯**：
  - `hc`、`hmono`：同上，連續且非增。
  - `hpos`：`f` 在 `[0, ∞)` 上非負。
  - `hB`：所有 `∫₀ⁿ f` 都 `≤ B`。
  - 結論：級數 `f(1) + f(2) + f(3) + ⋯` 收斂。

- **證明思路**：部分和遞增（每項 `≥ 0`），而且由 `integral_test` 的左半，部分和 `≤ ∫₀ⁿ f ≤ B`。單調收斂定理給出極限。

- **Lean 證明逐段解說**：

```lean
  have h0 : ∀ k : Nat, 0 ≤ f (natCast k + 1) := fun k => hpos _ (le_of_lt (natCast_succ_pos k))
  obtain ⟨S, hS, _⟩ := monotone_convergence (partialSum_mono h0)
    ⟨B, fun n => le_trans _ _ _ (integral_test hc hmono n).1 (hB n)⟩
  exact ⟨S, hS⟩
```

- `h0`：每一項非負（因為 `k + 1 > 0`）。
- `partialSum_mono h0`：部分和遞增。
- `⟨B, …⟩`：部分和的上界——`integral_test` 的第一個結論 `.1` 接上 `hB`。
- `monotone_convergence` 回傳極限 `S`、收斂性 `hS`，以及「每項 `≤ S`」（用 `_` 丟掉）。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `integral_self` | 若 `f` 在 `[a, a]` 連續，則 `∫ₐᵃ f = 0` | 用 `integral_bounds`，取 `m = M = f(a)`，兩邊都是 `f(a)·0 = 0`，`grind` 夾出等式。 |

## 本章值得注意的 Lean 寫法

- **`induction n with | zero => … | succ n ih => …`**：對自然數歸納的標準寫法。`ih` 是歸納假設（對 `n` 成立），目標是對 `n + 1`（`succ n`）成立。
- **用 `show` 把遞迴定義展開一層**：`partialSum u (n + 1)` 依定義等於 `partialSum u n + u n`，`natCast (n + 1)` 依定義等於 `natCast n + 1`；用 `show` 寫出展開後的樣子，後續的 `rw`/`grind` 才看得到這些結構。
- **具名參數**：`integral_bounds (f := f) (a := natCast n) … (m := …) (M := …)` 明確指定隱式參數。
- **`(integral_test hc hmono n).1`**：取出 `∧` 的左半。
- **`le_antisymm _ _ h2 h1`**（在 `integral_self` 中）：由 `x ≤ a` 與 `a ≤ x` 得 `x = a`。本庫的 `le_antisymm` 和 `le_trans` 都把兩個端點寫成顯式參數，所以要先填兩個 `_`。

## 小結

本章用「每一小段的面積被兩個長方形夾住」加上區間可加性與歸納法，證明了積分判別法的不等式，並得到收斂判別的推論。第 123 章（`LebRiemann`，`import Minilib.IntegralTest`）會用到本章的 `integral_self`。
