# 第 178 章　MaxModulus：整函數的最大模原理

> 原始檔：`Minilib/MaxModulus.lean`（約 159 行）　依賴：`Liouville`（第 177 章）、`Polar`（第 66 章）　新增公理：無（檔頭註明「本層零公理」）

## 本章重點

本章證明**最大模原理**（maximum modulus principle）的整函數版本：如果整函數 `f` 的絕對值 `|f|` 在某個閉圓盤 `|z − a| ≤ R` 上，於圓心 `a` 取得最大值，那麼 `f` 在整個圓盤上都等於 `f(a)`，也就是常數。

招牌定理有兩個：

- `max_on_circle_open`：若圓周上 `|f| ≤ |f(a)|`，則 `f` 在這條圓周上（參數 `0 < t < 2π` 的部分）恆等於 `f(a)`。
- `max_modulus`：上述的圓盤版本。

證明的關鍵是第 175 章的**平均值性質**（`f(a)` 等於 `f` 在圓周上的平均），加上一個實分析小引理 `integral_pos_of_pos`：非負連續函數只要在某個內點為正，積分就一定為正。

## 數學背景

### 最大模原理的直覺

「模」（modulus）就是複數的絕對值 `|z|`。最大模原理說：非常數的整函數（更一般地，全純函數），其 `|f|` 不可能在區域內部取得最大值，最大值只會出現在邊界。本章證明的是一個比較具體的形式：**若最大值出現在圓心，則函數在整個圓盤上是常數**。

### 平均值性質

第 175 章（`CMeanValue`）證明了：對整函數 `f` 和任意 `r ≠ 0`，

`∫₀^{2π} f(a + r·e^{it}) dt = 2π·f(a)`

（實部、虛部分開寫）。換句話說，`f(a)` 是 `f` 在圓周上的平均值。

### 證明想法（圓周版本）

設圓周上處處 `|f| ≤ |f(a)|`。令 `c = conj(f(a))`（`conj` 是共軛複數：`conj(x + iy) = x − iy`），定義實值函數

`φ(t) = |f(a)|² − Re(c·f(a + r·e^{it}))`。

1. **`φ ≥ 0`**：`Re(c·f) ≤ |c·f| = |f(a)|·|f| ≤ |f(a)|²`。
2. **`∫φ = 0`**：由平均值性質，`∫ Re(c·f) = Re(c·2π·f(a)) = 2π·|f(a)|²`，而 `∫ |f(a)|² dt = 2π·|f(a)|²`。
3. 非負連續函數積分為 0 ⇒ 處處為 0（否則用 `integral_pos_of_pos` 得到積分 > 0，矛盾）。所以 `Re(c·f) = |f(a)|²`。
4. 展開 `|f − f(a)|² = |f|² − 2Re(c·f) + |f(a)|² = |f|² − |f(a)|² ≤ 0`，所以 `f = f(a)`。

### 從圓周到圓盤

圓盤內任一點 `z ≠ a` 都可以寫成極座標 `z = a + |z − a|·e^{iθ}`，`0 ≤ θ < 2π`（第 66 章的 `polar`）。它落在半徑 `|z − a|` 的圓周上，套用圓周版本即可。唯一麻煩的是 `θ = 0`——因為圓周版本只處理 `0 < t < 2π`——此時改用半徑 `−|z − a|`、角度 `π` 的參數化描述同一點。

## 定義與符號

本章沒有新定義，沿用：

- `circ a r t = a + r·cis t`、`HasCDerivAt`、`PCont`（第 174、158 章）。
- `normSq z = z.re * z.re + z.im * z.im`，也就是 `|z|²`（第 62 章 `Complex`）。
- `conj z = ⟨z.re, -z.im⟩`，共軛複數。
- `integral g a b`：實函數在 `[a, b]` 的積分（第 57 章 `Integral`）。

## 招牌定理精講

### 定理：`integral_pos_of_pos`

- **Lean 敘述**：

```lean
theorem integral_pos_of_pos {g : Real → Real} {a b t : Real} (hg : ContinuousOn g a b)
    (h0 : ∀ x, a ≤ x → x ≤ b → 0 ≤ g x) (hat : a < t) (htb : t < b) (hpos : 0 < g t) : 0 < integral g a b := by
```

- **白話翻譯**：`g` 在 `[a, b]` 上連續（`hg`）、非負（`h0`），而且在某個內點 `t`（`a < t < b`）是正的（`hpos`），則 `∫_a^b g > 0`。

- **證明思路**：
  1. 連續性：取 `ε = g(t)/2`，得到 `δ`，在 `t` 附近 `g ≥ g(t)/2`。
  2. 取 `η = min(δ, t − a, b − t)/2`，則 `[t − η, t + η]` 完全落在 `[a, b]` 內，且其中 `g ≥ g(t)/2`。
  3. 把積分切成三段 `[a, t−η]`、`[t−η, t+η]`、`[t+η, b]`：兩邊的段 `≥ 0`，中間段 `≥ (g(t)/2)·2η > 0`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨δ, hδ, hc⟩ := hg t (le_of_lt hat) (le_of_lt htb) (g t * rhalf) (mul_pos hpos hr)
  -- …（省略：hm : 0 < min δ (min (t − a) (b − t))）
  obtain ⟨η, hη⟩ : ∃ η, η = LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) * rhalf := ⟨_, rfl⟩
```

這是第 1、2 步。`ContinuousOn g a b` 是一個函數：餵它點 `t`、`t` 在區間內的證據、以及 `ε`，它吐出 `δ`。接下來三個 `have`（`hηδ`、`hηa`、`hηb`）分別證 `η < δ`、`η < t − a`、`η < b − t`，手法都是「`min ≤` 各分量」加上「一半小於全部」。

```lean
  have hlow : ∀ y, t - η ≤ y → y ≤ t + η → g t * rhalf ≤ g y := fun y hy1 hy2 => by
    rcases em (y = t) with e | e
    -- …（y = t 直接成立；y ≠ t 時用 hc 與絕對值展開）
```

`hlow`：中間段上 `g ≥ g(t)/2`。這裡的連續性定義要求 `y ≠ t`，所以用 `em`（排中律）分兩種情況。

```lean
  rw [integral_add_interval (show a ≤ t - η by grind) (show t - η ≤ b by grind) hg,
    integral_add_interval (show t - η ≤ t + η by grind) (show t + η ≤ b by grind) (sub _ _ (by grind) (le_refl _))]
  have i1 := integral_mono … (fun x h1 h2 => h0 x h1 (by grind))
  have i2 := integral_mono … (fun x h1 h2 => hlow x h1 h2)
  have i3 := integral_mono … (fun x h1 h2 => h0 x (by grind) h2)
  rw [integral_const] at i1 i2 i3
  have := mul_pos (mul_pos hpos hr) (show 0 < t + η - (t - η) by grind)
  grind
```

`integral_add_interval` 把 `∫_a^b` 切成 `∫_a^{t−η} + ∫_{t−η}^b`，再切一次。三個 `integral_mono`（積分的單調性）分別和常數函數 `0`、`g(t)/2`、`0` 比較，`integral_const` 算出常數的積分，最後 `grind` 把三個不等式加起來。

### 定理：`max_on_circle_open`

- **Lean 敘述**：

```lean
theorem max_on_circle_open {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex) {r : Real}
    (hr : r ≠ 0) (hmax : ∀ t, abs (f (circ a r t)) ≤ abs (f a)) :
    ∀ t, 0 < t → t < pi + pi → f (circ a r t) = f a := by
```

- **白話翻譯**：`f` 是整函數（`hd`），`r ≠ 0`，且圓周 `a + r·cis t` 上處處 `|f| ≤ |f(a)|`（`hmax`）。則對所有 `0 < t < 2π`，`f(a + r·cis t) = f(a)`。（檔頭說明裡寫的是 `max_on_circle`，實際定理名稱是 `max_on_circle_open`，「open」指 `t` 只取開區間 `(0, 2π)`，因為 `integral_pos_of_pos` 需要內點。）

- **證明思路**：即上面「數學背景」的四步。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨h1, h2⟩ := mean_value hd a hr
```

取出平均值性質的實部 `h1` 和虛部 `h2`。

```lean
  have hφ : ∀ t, 0 ≤ normSq (f a) - (conj (f a) * f (circ a r t)).re := fun t => by
    have := re_le_abs (conj (f a) * f (circ a r t))
    rw [abs_mul, abs_conj] at this
    have m := mul_le_mul_right (hmax t) (abs_nonneg (f a))
    rw [← mul_self_abs (f a)]; grind
```

第 1 步 `φ ≥ 0`：`re_le_abs` 是 `Re z ≤ |z|`；`|c·f| = |f(a)|·|f|`；`mul_self_abs` 是 `|z|·|z| = normSq z`。

```lean
  have eφ : (fun t => normSq (f a) - (conj (f a) * f (circ a r t)).re)
      = fun t => (fun _ => normSq (f a)) t + ((-(f a).re) * (fun s => (f (circ a r s)).re) t
          + (-(f a).im) * (fun s => (f (circ a r s)).im) t) := funext fun t => by
    -- …
  have hint : integral (fun t => normSq (f a) - (conj (f a) * f (circ a r t)).re) 0 (pi + pi) = 0 := by
    rw [eφ, integral_add …, integral_add …,
      integral_const_mul _ h2p cre, integral_const_mul _ h2p cim, h1, h2, integral_const]
    unfold normSq; grind
```

第 2 步 `∫φ = 0`：先用 `eφ` 把 `φ` 寫成「常數 + 常數×實部 + 常數×虛部」，這樣才能用積分的線性一項一項拆開，再代入 `h1`、`h2`。`funext` 是「兩函數在每點相等 ⇒ 函數相等」。

```lean
  intro t ht0 ht1
  have hz : normSq (f a) - (conj (f a) * f (circ a r t)).re = 0 := by
    rcases em (… = 0) with e | e
    · exact e
    · exfalso
      have hp : 0 < … := ⟨hφ t, fun e' => e e'.symm⟩
      have := integral_pos_of_pos (g := fun t => …) (…連續性…) (fun x _ _ => hφ x) ht0 ht1 hp
      grind
```

第 3 步：反證。若 `φ(t) ≠ 0`，又 `φ(t) ≥ 0`，則 `φ(t) > 0`，`integral_pos_of_pos` 說積分 > 0，與 `hint` 矛盾。（本庫的 `0 < x` 定義成 `0 ≤ x ∧ 0 ≠ x`，所以 `⟨hφ t, …⟩` 是把兩部分組起來。）

```lean
  have hns := normSq_sub (f (circ a r t)) (f a)
  have hle : normSq (f (circ a r t)) ≤ normSq (f a) := by …
  have h0 : normSq (f (circ a r t) - f a) = 0 :=
    LinearOrderedField.le_antisymm _ _ (by grind) (normSq_nonneg _)
  have := normSq_eq_zero h0; grind
```

第 4 步：`normSq_sub` 是展開公式 `|z − w|² = |z|² − 2Re(conj w · z) + |w|²`。代入 `hz` 後 `|f − f(a)|² ≤ 0`，配合 `≥ 0` 用反對稱律得 `= 0`，所以 `f(circ) = f(a)`。

### 定理：`max_modulus`

- **Lean 敘述**：

```lean
theorem max_modulus {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex) {R : Real}
    (hmax : ∀ z, abs (z - a) ≤ R → abs (f z) ≤ abs (f a)) : ∀ z, abs (z - a) ≤ R → f z = f a := by
```

- **白話翻譯**：`f` 是整函數，且閉圓盤 `|z − a| ≤ R` 上處處 `|f(z)| ≤ |f(a)|`（最大值在圓心）。則圓盤上每一點 `f(z) = f(a)`。

- **證明思路**：`z = a` 顯然。否則用極座標 `z − a = |z − a|·cis θ`，`z` 在半徑 `|z − a|` 的圓周上（整條圓周都在圓盤內，所以前提成立）。`θ > 0` 時直接套 `max_on_circle_open`；`θ = 0` 時改用半徑 `−|z − a|`、角度 `π`：`a + (−r)·cis π = a + r = a + r·cis 0`。

- **Lean 證明逐段解說**：

```lean
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := polar hza
  -- …
  have onc : ∀ r t, LinearOrderedField.abs r = abs (z - a) → abs (circ a r t - a) ≤ R := fun r t h => by
    rw [abs_circ_sub, h]; exact hz
  have hz' : z = circ a (abs (z - a)) θ := by unfold circ; rw [← hθ]; grind
```

`polar` 給出角度 `θ ∈ [0, 2π)`。`onc`：半徑絕對值等於 `|z − a|` 的圓周都在圓盤內。`hz'`：`z` 就是那條圓周上角度 `θ` 的點。

```lean
  rcases em (θ = 0) with h0 | h0
  · -- `z = a + r`：用半徑 `−r` 的圓周、`t = π`
    have hc := max_on_circle_open hd a (r := -abs (z - a)) … pi pi_pos (by have := pi_pos; grind)
    have e2 : circ a (-abs (z - a)) pi = circ a (abs (z - a)) 0 := by
      generalize abs (z - a) = r
      unfold circ
      rw [show cis pi = ofReal (-1) * cis 0 by …]
      rw [ofReal_neg, ofReal_neg, ofReal_one]; grind
    rw [e2, ← h0, ← hz'] at hc
    exact hc
  · rw [hz']
    exact max_on_circle_open hd a (r := abs (z - a)) … θ ⟨hθ0, fun h => h0 h.symm⟩ hθ1
```

`θ = 0` 的分支：`e2` 用 `cos π = −1`、`sin π = 0` 證 `cis π = (−1)·cis 0`，於是兩種參數化描述同一點。`θ ≠ 0` 的分支：`0 ≤ θ` 且 `θ ≠ 0` 組成 `0 < θ`，直接套用。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `normSq_sub` | `|z − w|² = |z|² − 2·Re(conj w · z) + |w|²` | 展開 `normSq`、`conj` 的定義，`grind` |
| `re_le_abs` | `Re z ≤ |z|` | `Re z ≤ |Re z| ≤ |z|` 串起來 |

## 本章值得注意的 Lean 寫法

- **`rcases em P with e | e`**：`em P` 是排中律 `P ∨ ¬P`，`rcases` 把它拆成兩個分支分別處理。本庫大量用它代替 `by_cases`。
- **`exfalso`**：把目標換成 `False`，準備推出矛盾。
- **`⟨h, fun e' => …⟩` 組出 `0 < x`**：本庫的嚴格不等式定義為「`≤` 且不相等」，所以用二元組建構。
- **`funext fun t => by …`**：證明兩個函數相等，只需對每個 `t` 證值相等。
- **`(g := fun t => …)`**：明確指定隱含參數 `g`，因為被積函數是 lambda，Lean 自動推斷常會失敗。
- **`generalize abs (z - a) = r`**：把長算式換成新變數 `r`，讓後面的改寫與 `grind` 更單純。
- **`rw [e2, ← h0, ← hz'] at hc`**：在假設 `hc` 中連續改寫；`← h0` 是把 `0` 換回 `θ`（因為 `h0 : θ = 0`），`← hz'` 再把 `circ a |z−a| θ` 換回 `z`。

## 小結

本章把第 175 章的平均值性質和一個「正函數積分為正」的實分析引理結合，證出整函數的最大模原理：圓心若是 `|f|` 在閉圓盤上的最大值點，`f` 在圓盤上就是常數。目前函式庫中沒有其他模組 `import Minilib.MaxModulus`，它是複分析系列的一個終點。
