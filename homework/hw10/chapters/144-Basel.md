# 第 144 章　Basel：Basel 問題 `∑ 1/n² = π²/6`

> 原始檔：`Minilib/Basel.lean`（約 304 行）　依賴：`SinPowIntegral`（第 139 章）、`Jordan`（第 143 章）、`IntegralMVT`（第 131 章）　新增公理：無

## 本章重點

本章證明數學史上最有名的級數之一——**Basel 問題**（巴塞爾問題，1735 年由 Euler 解決）：

```
1/1² + 1/2² + 1/3² + 1/4² + ⋯ = π²/6
```

招牌定理是最後的 `basel`。證明採用 Matsuoka（松岡）在 1961 年發表的「純積分」證法：定義兩串積分 `Iₙ = ∫₀^{π/2} cos²ⁿ x dx`、`Jₙ = ∫₀^{π/2} x² cos²ⁿ x dx`，用**分部積分**證出一個「伸縮」恆等式 `1/(n+1)² = 2(Jₙ/Iₙ − Jₙ₊₁/Iₙ₊₁)`（`tele`），再用上一章的 **Jordan 不等式**證明餘項 `Jₙ/Iₙ` 趨近 0（`aa_bound`）。整個過程只用到微積分基本定理、分部積分與不等式估計，非常適合形式化。這一章是本庫「分析」部分的一個高峰，把第 55、65、72、131、139、143 章等許多工具串在一起。

## 數學背景

### 級數收斂是什麼意思

「`∑ uₖ = S`」的意思是：**部分和**（partial sum，前 n 項的和）`Sₙ = u₀ + u₁ + ⋯ + u_{n−1}` 當 `n → ∞` 時趨近 `S`。也就是說，對任意小的誤差 `ε > 0`，都存在一個 `N`，使得 `n ≥ N` 之後 `|Sₙ − S| < ε`。

### Matsuoka 證法的四步

令 `h = π/2`，定義

```
Iₙ = ∫₀ʰ cos²ⁿ x dx          （本章叫 II n）
Jₙ = ∫₀ʰ x² cos²ⁿ x dx       （本章叫 JJ n）
aₙ = Jₙ / Iₙ                  （本章叫 aa n）
```

**第一步：`I` 的遞迴。** 對 `Iₙ₊₁ = ∫ cos²ⁿ⁺¹ x · cos x dx` 做分部積分（取 `u = cos²ⁿ⁺¹`、`v = sin`），再利用 `sin² = 1 − cos²`，得到

```
(2n + 2)·Iₙ₊₁ = (2n + 1)·Iₙ
```

這和第 139 章（`SinPowIntegral`）處理 `∫ sinⁿ` 的方法相同。

**第二步：把 `I` 和 `J` 聯繫起來。** 對 `Iₙ₊₁ = ∫ cos²ⁿ⁺² x · 1 dx` 做分部積分（`v = x`），得到 `Iₙ₊₁ = (2n+2)·K`，其中 `K = ∫ x sin x cos²ⁿ⁺¹ x dx`。再對 `K` 做一次分部積分（`v = x²`），得到

```
2K = (2n + 1)·Jₙ − (2n + 2)·Jₙ₊₁
```

兩式合起來，再除以 `Iₙ₊₁` 並用第一步化簡，就得到**伸縮恆等式**：

```
1/(n+1)² = 2·(aₙ − aₙ₊₁)
```

**第三步：伸縮求和。** 「伸縮」（telescoping）是指像 `(a₀ − a₁) + (a₁ − a₂) + ⋯ + (a_{n−1} − aₙ) = a₀ − aₙ` 這樣中間項互相抵消。所以

```
∑_{k<n} 1/(k+1)² = 2·(a₀ − aₙ)
```

而 `a₀ = J₀/I₀ = (h³/3)/h = h²/3`，於是 `2a₀ = 2h²/3 = π²/6`。

**第四步：餘項趨近 0。** 只要證明 `aₙ → 0`。由 Jordan 不等式 `x ≤ h·sin x`（`0 ≤ x ≤ h`），平方得 `x² ≤ h²·sin² x`，所以

```
Jₙ ≤ h² ∫ sin² x cos²ⁿ x dx = h²(Iₙ − Iₙ₊₁) = h²·Iₙ/(2n+2)
```

（最後一個等號來自第一步。）兩邊除以 `Iₙ`：`aₙ·(2n+2) ≤ h²`，所以 `0 ≤ aₙ ≤ h²/(2n+2) → 0`。

## 定義與符號

本章新增四個定義，全都是 `noncomputable def`（因為積分 `integral` 是用極限定義的，無法真的「算」出來）：

```lean
/-- `Iₙ = ∫₀ʰ cos²ⁿ`。 -/
noncomputable def II (n : Nat) : Real := integral (fun x => npow (cos x) (n + n)) 0 halfPi

/-- `Jₙ = ∫₀ʰ x² cos²ⁿ`。 -/
noncomputable def JJ (n : Nat) : Real := integral (fun x => x * x * npow (cos x) (n + n)) 0 halfPi

/-- `K = ∫₀ʰ sin x · cos²ⁿ⁺¹ x · x dx`。 -/
noncomputable def KK (n : Nat) : Real := integral (fun x => sin x * npow (cos x) (n + n + 1) * x) 0 halfPi

/-- `aₙ = Jₙ/Iₙ`。 -/
noncomputable def aa (n : Nat) : Real := JJ n * inv (II n)
```

- `integral f a b`：`f` 在 `[a, b]` 上的（黎曼）積分，定義在第 57 章（`Integral`）。
- `npow y k`：`y` 的 `k` 次方，遞迴定義為 `npow a 0 = 1`、`npow a (n+1) = npow a n * a`（第 3 章 `Algebra`）。注意指數寫成 `n + n` 而不是 `2 * n`，因為 `n + n` 在證明中比較好處理。
- `inv`：倒數（乘法反元素），`x * inv y` 就是 `x / y`。
- `halfPi`：`π/2`（第 65 章 `Pi`）；`pi` 定義為 `halfPi + halfPi`。

另外用到第 18 章（`Series`）的兩個定義：

```lean
noncomputable def partialSum (u : Nat → Real) : Nat → Real
  | 0 => 0
  | n + 1 => partialSum u n + u n

def HasSum (u : Nat → Real) (S : Real) : Prop := SeqTendsTo (partialSum u) S
```

`partialSum u n` 是前 n 項和 `u 0 + ⋯ + u (n−1)`；`HasSum u S` 表示部分和收斂到 `S`。

## 招牌定理精講

### 定理：`Minilib.FTC.tele`

- **Lean 敘述**：

  ```lean
  /-- **伸縮**：`1/(n+1)² = 2(aₙ − aₙ₊₁)`。 -/
  theorem tele (n : Nat) : inv (natCast (n + 1) * natCast (n + 1)) = (1 + 1) * (aa n - aa (n + 1)) := by
  ```

- **白話翻譯**：對每個自然數 `n`，`1/(n+1)² = 2·(aₙ − aₙ₊₁)`。這裡 `natCast` 是把自然數轉成實數的函式；`1 + 1` 就是實數 2（本庫的實數雖然可以寫 `2`，但它被定義成 `natCast 2`；本章習慣寫成 `1 + 1`，讓 `grind` 直接當作環運算處理）。
- **證明思路**：把三條分部積分的結果 `I_succ`、`I_K`、`K_J` 合起來：
  1. `I_K` 與 `K_J`：`2·Iₙ₊₁ = (2n+2)·((2n+1)Jₙ − (2n+2)Jₙ₊₁)`。
  2. 兩邊除以 `Iₙ₊₁`，並用 `I_succ` 推出的 `(2n+1)/Iₙ₊₁ = (2n+2)/Iₙ`，得到 `2 = (2n+2)²·(aₙ − aₙ₊₁)`。
  3. `2n+2 = 2(n+1)`，所以 `2 = 4(n+1)²(aₙ − aₙ₊₁)`，即 `1/(n+1)² = 2(aₙ − aₙ₊₁)`。
- **Lean 證明逐段解說**：

  第一段：收集材料。

  ```lean
    have hA := II_pos n; have hB := II_pos (n + 1)
    have iA := mul_inv_cancel _ (fun e => hA.2 e.symm); have iB := mul_inv_cancel _ (fun e => hB.2 e.symm)
    have h1 := I_succ n; have h2 := I_K n; have h3 := K_J n
    have hN : (natCast (n + n) : Real) = natCast (n + 1) + natCast (n + 1) - 1 - 1 := by
      rw [natCast_add, natCast_add, natCast_one]; grind
  ```

  `II_pos` 保證 `Iₙ > 0`（所以可以除）；`iA`、`iB` 是 `Iₙ · Iₙ⁻¹ = 1` 與 `Iₙ₊₁ · Iₙ₊₁⁻¹ = 1`。`h1`～`h3` 是三條分部積分公式。`hN` 把自然數的 `n + n` 轉成實數運算。

  第二段（`r1`）：從 `I_succ` 得到 `(2n+1)·Iₙ₊₁⁻¹ = (2n+2)·Iₙ⁻¹`。

  ```lean
    have r1 : (natCast (n + n) + 1) * inv (II (n + 1)) = (natCast (n + n) + 1 + 1) * inv (II n) := by
      have := congrArg (fun t => t * (inv (II n) * inv (II (n + 1)))) h1
      -- …（省略：用 grind 重排乘法順序，再以 iA、iB 消去）
      grind
  ```

  `congrArg f h` 的意思是「若 `a = b`，則 `f a = f b`」。這裡把 `h1` 的兩邊同乘 `Iₙ⁻¹·Iₙ₊₁⁻¹`。

  第三段（`r2`）：得到 `2 = (2n+2)²·(aₙ − aₙ₊₁)`。

  ```lean
    have r2 : (1 + 1) = (natCast (n + n) + 1 + 1) * (natCast (n + n) + 1 + 1) * (aa n - aa (n + 1)) := by
      have e : (1 + 1) * II (n + 1) = (natCast (n + n) + 1 + 1) * ((natCast (n + n) + 1) * JJ n - (natCast (n + n) + 1 + 1) * JJ (n + 1)) := by
        rw [h2, ← h3]; grind
      have := congrArg (fun t => t * inv (II (n + 1))) e
      -- …（省略）
      unfold aa
      have r1' := congrArg (fun t => (natCast (n + n) + 1 + 1) * JJ n * t) r1
      grind
  ```

  `e` 就是紙筆證明的步驟 1；`rw [h2, ← h3]` 先把 `Iₙ₊₁` 換成 `(2n+2)·K`，再把 `2K` 反向換成 `J` 的組合（`←` 表示由右往左改寫）。接著除以 `Iₙ₊₁`，並用 `r1` 把 `(2n+1)/Iₙ₊₁` 換成 `(2n+2)/Iₙ`。

  第四段：把 `2n+2` 換成 `2(n+1)`，再解出 `1/(n+1)²`。

  ```lean
    have hN2 : natCast (n + n) + 1 + 1 = (1 + 1) * (natCast (n + 1) : Real) := by rw [hN]; grind
    rw [hN2] at r2
    have : (1 + 1) * (aa n - aa (n + 1)) * (natCast (n + 1) * natCast (n + 1)) = 1 := by
      have : (1 + 1) * ((1 + 1) * (aa n - aa (n + 1)) * (natCast (n + 1) * natCast (n + 1))) = (1 + 1) * 1 := by grind
      grind
    calc inv (natCast (n + 1) * natCast (n + 1))
        = inv (natCast (n + 1) * natCast (n + 1)) * ((1 + 1) * (aa n - aa (n + 1)) * (natCast (n + 1) * natCast (n + 1))) := by
          rw [this, mul_one]
      _ = (1 + 1) * (aa n - aa (n + 1)) * ((natCast (n + 1) * natCast (n + 1)) * inv (natCast (n + 1) * natCast (n + 1))) := by grind
      _ = _ := by rw [iq, mul_one]
  ```

  `r2` 變成 `2 = 4(n+1)²·D`（`D = aₙ − aₙ₊₁`），兩邊消去一個 2 得到 `2D·(n+1)² = 1`。最後的 `calc` 是一串等式鏈：`1/(n+1)² = 1/(n+1)² · (2D(n+1)²) = 2D · ((n+1)²/(n+1)²) = 2D`。

### 定理：`Minilib.FTC.aa_bound`

- **Lean 敘述**：

  ```lean
  theorem aa_bound (n : Nat) : 0 ≤ aa n ∧ aa n * (natCast (n + n) + 1 + 1) ≤ halfPi * halfPi := by
  ```

- **白話翻譯**：對每個 `n`，`aₙ ≥ 0` 且 `aₙ·(2n+2) ≤ (π/2)²`。換句話說 `0 ≤ aₙ ≤ (π/2)²/(2n+2)`，所以 `aₙ → 0`。這是本章唯一用到 Jordan 不等式的地方。
- **證明思路**：
  1. `Jₙ ≥ 0`：被積函數 `x²·cos²ⁿ x = x²·(cosⁿ x)²` 是平方的乘積，非負。
  2. `Jₙ ≤ h²(Iₙ − Iₙ₊₁)`：逐點比較 `x² cos²ⁿ x ≤ h² sin² x cos²ⁿ x`（Jordan），積分保持大小關係，再用 `sin² = 1 − cos²` 把右邊拆開。
  3. `(Iₙ − Iₙ₊₁)(2n+2) = Iₙ`（由 `I_succ`）。
  4. 合起來除以 `Iₙ`。
- **Lean 證明逐段解說**：

  非負性：

  ```lean
    have hJ0 : 0 ≤ JJ n := by
      have := integral_mono halfPi_nonneg (fun x _ _ => continuousAt_const 0 x) (cJ (n + n))
        (fun x _ _ => by rw [npow_even]; exact mul_nonneg (sq_nonneg x) (sq_nonneg _))
      rw [integral_const] at this; unfold JJ; grind
  ```

  `integral_mono`（積分的單調性：`f ≤ g` 則 `∫f ≤ ∫g`）拿常數函數 0 和 `x² cos²ⁿ x` 比較。`npow_even` 把 `cos²ⁿ` 寫成 `cosⁿ · cosⁿ`，於是兩個因子都是平方（`sq_nonneg`）。

  Jordan 不等式登場：

  ```lean
      have hm := integral_mono (f := fun x => x * x * npow (cos x) (n + n))
        (g := fun x => halfPi * halfPi * (sin x * sin x * npow (cos x) (n + n))) halfPi_nonneg (cJ (n + n))
        -- …（省略：g 的連續性）
        (fun x h0 h1 => by
          have j := jordan h0 h1
          have s0 : 0 ≤ npow (cos x) (n + n) := by rw [npow_even]; exact sq_nonneg _
          have sq := mul_le_mul_right j h0
          have sq2 := mul_le_mul_left j (halfPi * sin x) (le_trans _ _ _ h0 j)
          have := mul_le_mul_right (le_trans _ _ _ sq sq2) s0
          show x * x * npow (cos x) (n + n) ≤ halfPi * halfPi * (sin x * sin x * npow (cos x) (n + n))
          grind)
  ```

  逐點不等式的證明：`j : x ≤ h·sin x`。`sq`：`x·x ≤ (h sin x)·x`；`sq2`：`(h sin x)·x ≤ (h sin x)(h sin x)`（需要 `h sin x ≥ 0`，由 `0 ≤ x ≤ h sin x` 得到）。兩者串起來得 `x² ≤ (h sin x)²`，再乘上非負的 `cos²ⁿ x`。

  接著用事先準備的函式等式 `e`（`h² sin² x cos²ⁿ x = h² cos²ⁿ x − h² cos²ⁿ⁺² x`）配合 `integral_add`、`integral_const_mul` 把右邊積分拆成 `h²·Iₙ − h²·Iₙ₊₁`。

  收尾：

  ```lean
    have h1 := I_succ n
    -- `(Iₙ − Iₙ₊₁)(N + 2) = Iₙ`
    have hdiff : (II n - II (n + 1)) * (natCast (n + n) + 1 + 1) = II n := by grind
    constructor
    · unfold aa; exact mul_nonneg hJ0 (le_of_lt (inv_pos hA))
    · unfold aa
      -- …（省略：把 hJle 兩邊乘 (2n+2)/Iₙ，用 hdiff、iA 化簡）
      grind
  ```

  `constructor` 把「A 且 B」的目標拆成兩個子目標分別證明。

### 定理：`Minilib.FTC.basel`

- **Lean 敘述**：

  ```lean
  /-- **Basel 問題**：`Σ_{k≥1} 1/k² = π²/6`。 -/
  theorem basel : Series.HasSum (fun k => inv (natCast (k + 1) * natCast (k + 1))) (pi * pi * inv (1 + 1 + 1 + 1 + 1 + 1)) := by
  ```

- **白話翻譯**：級數 `∑_{k=0}^∞ 1/(k+1)²`（也就是 `1/1² + 1/2² + ⋯`）的和等於 `π·π/6`（6 寫成六個 1 相加）。
- **證明思路**：
  1. 先證 `π²/6 = 2a₀`（`aa_zero` 給 `a₀ = h²/3`，而 `π = 2h`）。
  2. 由 `partial_eq`，部分和 `= 2(a₀ − aₙ)`，所以誤差 `|部分和 − π²/6| = 2aₙ`。
  3. 給定 `ε > 0`，用阿基米德性質取 `N > h²/ε`。對 `n ≥ N`，`2aₙ(n+1) ≤ h² < εN ≤ ε(n+1)`，所以 `2aₙ < ε`。
- **Lean 證明逐段解說**：

  第一段：改寫目標的極限值。

  ```lean
    have hpi : pi * pi * inv (1 + 1 + 1 + 1 + 1 + 1) = (1 + 1) * aa 0 := by
      rw [aa_zero]
      -- …（省略：證明 inv 6 · 2 = inv 3，即 2/6 = 1/3）
      grind
    rw [hpi]
  ```

  第二段：進入 ε-N 定義。

  ```lean
    intro ε hε
    obtain ⟨N, hN⟩ := archimedean (halfPi * halfPi * inv ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [partial_eq, show (1 + 1) * (aa 0 - aa n) - (1 + 1) * aa 0 = -((1 + 1) * aa n) by grind, abs_neg]
    obtain ⟨b0, b1⟩ := aa_bound n
    rw [abs_of_nonneg (by grind)]
  ```

  `HasSum` 展開後是「`∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → |Sₙ − L| < ε`」，所以 `intro ε hε` 取出 ε。`archimedean x` 說「存在自然數 N 大於 x」。`refine ⟨N, fun n hn => ?_⟩` 給出 N，留下 `?_` 這個洞待證。之後把誤差改寫成 `|−2aₙ| = 2aₙ`。

  第三段：準備不等式。

  ```lean
    have m := mul_lt_mul_left hN hε
    rw [show ε * (halfPi * halfPi * inv ε) = halfPi * halfPi * (ε * inv ε) by grind, ie, mul_one] at m
    -- `2aₙ(n+1) ≤ h² < ε·N ≤ ε(n + 1)`
    have b1' : (1 + 1) * aa n * (natCast n + 1) ≤ halfPi * halfPi := by rw [hnn] at b1; grind
    have := natCast_nonneg n
    generalize (natCast n : Real) = A at *
    generalize (natCast N : Real) = B at *
  ```

  `m` 是 `h² < ε·N`。`generalize (natCast n : Real) = A at *` 把所有出現的 `natCast n` 換成新變數 `A`，讓 `grind` 把它當普通實數看待，比較容易推理。

  第四段：證明 `2aₙ < ε`。

  ```lean
    rcases le_total ε ((1 + 1) * aa n) with h | h
    · exfalso
      have m2 := mul_le_mul_right h (show (0 : Real) ≤ A + 1 by grind)
      have m3 := mul_le_mul_left hNn ε (le_of_lt hε)
      grind
    · rcases em ((1 + 1) * aa n = ε) with e | e
      · exfalso
        -- …（省略：與上面類似的矛盾）
        grind
      · exact ⟨h, e⟩
  ```

  本庫的 `<` 是「`≤` 且 `≠`」，所以分兩次討論：若 `ε ≤ 2aₙ`，則 `ε(n+1) ≤ 2aₙ(n+1) ≤ h² < εN ≤ εn`，矛盾（`exfalso` 把目標換成「假」）；若 `2aₙ ≤ ε`，再用排中律 `em` 分 `2aₙ = ε`（同樣矛盾）與 `2aₙ ≠ ε`，後者正好組成 `2aₙ < ε`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `deriv_cos_pow` | `(cosᵏ x)' = k·cosᵏ⁻¹ x·(−sin x)` | 連鎖律 `deriv_comp` 加 `deriv_npow` |
| `cont_cos_pow`、`cS`、`cC` | `cosᵏ`、`sin`、`cos` 連續 | 可微 ⇒ 連續 |
| `npow_zero_s` | `0ᵏ⁺¹ = 0` | 展開 `npow` 定義 |
| `cos_pow_succ` | `cosᵏ⁺¹ = cosᵏ · cos` | `rfl`（定義直接成立） |
| `halfPi_nonneg` | `0 ≤ π/2` | 由 `halfPi_pos` |
| `I_succ` | `(2n+2)Iₙ₊₁ = (2n+1)Iₙ` | 分部積分 `u = cos²ⁿ⁺¹, v = sin`，配 `sin² + cos² = 1` |
| `cK`、`cJ` | `K`、`J` 的被積函數連續 | 連續函數乘積 |
| `I_K` | `Iₙ₊₁ = (2n+2)·K` | 分部積分 `u = cos²ⁿ⁺², v = x` |
| `K_J` | `2K = (2n+1)Jₙ − (2n+2)Jₙ₊₁` | 分部積分 `u = sin·cos²ⁿ⁺¹, v = x²` |
| `II_zero` | `I₀ = π/2` | 被積函數是常數 1 |
| `II_pos` | 每個 `Iₙ > 0` | 對 n 遞迴，利用 `I_succ` |
| `partial_eq` | `∑_{k<n} 1/(k+1)² = 2(a₀ − aₙ)` | 對 n 遞迴，每步套 `tele` |
| `npow_even` | `t²ⁿ = tⁿ·tⁿ` | 對 n 遞迴 |
| `aa_zero` | `a₀ = (π/2)²/3` | `J₀ = ∫x² = h³/3`（`integral_npow`）、`I₀ = h` |

## 本章值得注意的 Lean 寫法

- **`noncomputable def`**：定義中用到無法實際計算的東西（例如由極限定義的積分）時要加 `noncomputable`。
- **用具名引數呼叫分部積分**：`integral_by_parts (u := …) (v := …) (u' := …) (v' := …)`。分部積分公式是

  ```lean
  theorem integral_by_parts {u v u' v' : Real → Real} {a b : Real} (hab : a ≤ b)
      (hu : ∀ t, HasDerivAt u t (u' t)) (hv : ∀ t, HasDerivAt v t (v' t))
      (hu' : ContinuousOn u' a b) (hv' : ContinuousOn v' a b) :
      integral (fun x => u x * v' x) a b = u b * v b - u a * v a - integral (fun x => u' x * v x) a b
  ```

  本章每次呼叫都先指定四個函式，再提供導數與連續性的證明。
- **`funext`**：「兩個函式在每一點都相等，則兩函式相等」。本章常用 `have e1 : (fun x => …) = fun x => … := funext fun x => by …` 先把被積函數改寫成方便的形狀，再 `rw [e1] at hbp`。
- **`show … ; grind`**：先用 `show` 把目標換成定義上相等、但寫法更明確的式子（例如把 `npow (cos x) (n+n+1+1)` 展開成 `npow (cos x) (n+n) * cos x * cos x`），再交給 `grind`。
- **`omega` 處理自然數指數**：`show (n + 1) + (n + 1) = n + n + 1 + 1 by omega` 這類指數上的自然數等式都交給 `omega`。
- **用模式比對做歸納**：`II_pos`、`partial_eq`、`npow_even` 都寫成

  ```lean
  theorem II_pos : ∀ n, 0 < II n
    | 0 => …
    | n + 1 => … II_pos n …
  ```

  這是「結構遞迴」：在 `n + 1` 的情形直接呼叫 `II_pos n`，相當於歸納法的歸納假設。
- **`congrArg (fun t => t * c) h`**：把等式 `h` 兩邊同時乘上 `c`。
- **`calc`**：寫一串 `a = b = c = …` 的等式鏈，每一步附上理由。
- **`rcases le_total a b with h | h`** 與 **`rcases em P with e | e`**：分情形討論；`le_total` 給「`a ≤ b` 或 `b ≤ a`」，`em` 是排中律「`P` 或 `¬P`」。
- **`exfalso`**：把目標改成 `False`，表示「這個情形不可能，要推出矛盾」。
- **`generalize e = A at *`**：把複雜的式子 `e` 換成新變數 `A`，幫助自動化 tactic 推理。
- **數字寫成 `1 + 1 + 1`**：本庫中實數的 `2`、`3`… 是透過 `natCast` 定義的（見第 12 章 `Real` 的 `OfNat` 實例），要用時還得展開；本章乾脆把 3、6 寫成 1 的連加，`grind` 可以直接處理。

## 小結

本章用 Matsuoka 的積分技巧完整形式化了 Basel 問題：三次分部積分得到伸縮恆等式 `tele`，Jordan 不等式給出餘項估計 `aa_bound`，最後用 ε-N 定義證出 `basel : ∑ 1/(k+1)² = π²/6`。目前函式庫中沒有其他模組 `import Minilib.Basel`，它是一個「終點」型的成果。同樣用 `∫ cosⁿ`／`∫ sinⁿ` 遞迴的技巧，在第 146–147 章（`WallisPrep`、`Wallis`）還會再出現，用來證明 Wallis 乘積公式。
