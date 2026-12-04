# 第 190 章　LogTaylor：`log(1 + u)` 與 `log(1 − s)` 的三階估計

> 原始檔：`Minilib/LogTaylor.lean`（約 152 行）　依賴：`LogBounds`（第 187 章）　新增公理：無（本層零公理；用到的完備性是透過均值定理間接取得）

## 本章重點

這章證明了自然對數在 1 附近的兩個「三階誤差」估計：

- 當 `u ≥ 0`：`0 ≤ log(1 + u) − u + u²/2 ≤ u³`。
- 當 `0 ≤ s ≤ 1/2`：`−s³ ≤ log(1 − s) + s + s²/2 ≤ 0`。

白話說，就是「`log(1 + x) ≈ x − x²/2`，而且誤差不超過 `|x|³`」。招牌定理是 `Log.log_one_add_taylor` 與 `Log.log_one_sub_taylor`。這兩個估計是下一個大目標——**局部極限定理**（第 192 章 `LocalLimit`，二項分布機率趨近常態密度）——的關鍵工具：那裡要把 `log(二項係數)` 展開到二次項，並控制誤差。

## 數學背景

### Taylor 展開是什麼

Taylor 展開（Taylor expansion）就是「用多項式去逼近函式」。對 `log(1 + x)`，課本公式是

```
log(1 + x) = x − x²/2 + x³/3 − x⁴/4 + …     （|x| < 1）
```

如果只保留前兩項 `x − x²/2`，剩下的「誤差」大約是 `x³/3` 這個量級。本章不使用無窮級數，而是直接證明一個**明確的不等式**，把誤差夾在 `0` 和 `u³` 之間（或 `−s³` 和 `0` 之間）。

### 用「導數不小於 0 ⇒ 函式遞增」來證不等式

想證明 `g(u) ≥ 0`（對所有 `u ≥ 0`），一個經典手法是：

1. 先算 `g(0) = 0`；
2. 再證明 `g'(t) ≥ 0`（對所有 `0 < t < u`）；
3. 由均值定理（mean value theorem）推出 `g` 在 `[0, u]` 上遞增，所以 `g(u) ≥ g(0) = 0`。

本章兩個定理都用這個手法，總共四次（每個定理有上下界兩個方向）。

### 紙筆計算：`u ≥ 0` 的情形

令 `f(u) = log(1 + u) − u + u²/2`。微分：

```
f'(t) = 1/(1+t) − 1 + t = t²/(1+t)
```

（通分：`1 − (1+t) + t(1+t) = t²`。）因為 `t ≥ 0`，有 `0 ≤ t²/(1+t) ≤ t²`。

- 下界：`f' ≥ 0` 且 `f(0) = 0` ⇒ `f(u) ≥ 0`。
- 上界：令 `h(u) = u³ − f(u)`，則 `h'(t) = 3t² − t²/(1+t) ≥ 3t² − t² ≥ 0`，`h(0) = 0` ⇒ `f(u) ≤ u³`。

（其實上界可以更緊，例如 `u³/3`，但 `u³` 已經夠用。）

### 紙筆計算：`0 ≤ s ≤ 1/2` 的情形

令 `g(s) = log(1 − s) + s + s²/2`。微分：

```
g'(t) = −1/(1−t) + 1 + t = −t²/(1−t)
```

因為 `0 ≤ t ≤ 1/2`，有 `1 − t ≥ 1/2`，所以 `0 ≤ 1/(1−t) ≤ 2`，進而 `−2t² ≤ g'(t) ≤ 0`。

- 上界：`−g` 的導數 `≥ 0` ⇒ `g(s) ≤ g(0) = 0`。
- 下界：`g(s) + s³` 的導數 `= g'(t) + 3t² ≥ −2t² + 3t² ≥ 0` ⇒ `g(s) ≥ −s³`。

這裡 `s ≤ 1/2` 的限制就是為了讓 `1/(1−t) ≤ 2`。

### 為什麼都「乘以 2」

Lean 的原始碼把不等式全部乘上 2，寫成 `(1 + 1) * (log(1 + u) − u) + u * u` 這種形式，好避開分數 `1/2`。在本庫的實數裡，`2` 通常寫成 `1 + 1`，`u²` 寫成 `u * u`，`u³` 寫成 `u * u * u`。

## 定義與符號

本章沒有新的 `def`，沿用：

- `log`、`inv`（倒數 `1/x`）：來自第 61 章（`Log`）與實數體的運算。
- `HasDerivAt f a d`：「`f` 在 `a` 點可微，導數是 `d`」，來自第 13 章（`Limits`）。
- `ContinuousAt f t`：「`f` 在 `t` 點連續」；`ContinuousOn f a b` 定義為
  ```lean
  def ContinuousOn (f : F → F) (a b : F) : Prop :=
    ∀ x, a ≤ x → x ≤ b → ContinuousAt f x
  ```
  也就是「在閉區間 `[a, b]` 每一點都連續」。
- `monotone_of_deriv_nonneg`（第 14 章 `RealAnalysis`）：
  ```lean
  theorem monotone_of_deriv_nonneg {f f' : Real → Real} {a b : Real} (hcont : ContinuousOn f a b)
      (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
      (hpos : ∀ t, a < t → t < b → 0 ≤ f' t) :
      ∀ x y, a ≤ x → x ≤ y → y ≤ b → f x ≤ f y
  ```
  白話：`f` 在 `[a, b]` 連續、在 `(a, b)` 內導數存在且非負 ⇒ `f` 在 `[a, b]` 上遞增。這是本章四次使用的主力工具。

### 兩個輔助導數

```lean
theorem deriv_log_one_add {u : Real} (hu : -1 < u) : HasDerivAt (fun s => log (1 + s)) u (inv (1 + u)) :=
  deriv_eq_of (deriv_comp (g := log) (deriv_add (deriv_const 1 u) (deriv_id u)) (deriv_log (by grind))) (by grind)

theorem deriv_log_one_sub {s : Real} (hs : s < 1) : HasDerivAt (fun t => log (1 - t)) s (-inv (1 - s)) :=
  deriv_eq_of (deriv_comp (g := log) (deriv_sub (deriv_const 1 s) (deriv_id s)) (deriv_log (by grind))) (by grind)
```

- `deriv_log_one_add`：`u > −1` 時，`(log(1 + s))' = 1/(1 + u)`。
- `deriv_log_one_sub`：`s < 1` 時，`(log(1 − t))' = −1/(1 − s)`。

證明就是**連鎖律**（chain rule，合成函式的微分法則）：`deriv_comp` 把外層 `log` 的導數 `deriv_log`（`(log y)' = 1/y`，要求 `y > 0`）和內層 `1 + s`（由 `deriv_add`、`deriv_const`、`deriv_id` 組出導數 `0 + 1`）乘起來。最後 `deriv_eq_of` 把導數值「`1/(1+u) * (0 + 1)`」改寫成乾淨的 `inv (1 + u)`，兩者相等由 `grind` 自動驗證。`deriv_log` 需要的 `0 < 1 + u` 也由 `grind` 從 `-1 < u` 推出。

## 招牌定理精講

### 定理：`Minilib.Log.log_one_add_taylor`

- **Lean 敘述**：
  ```lean
  theorem log_one_add_taylor {u : Real} (hu : 0 ≤ u) :
      0 ≤ (1 + 1) * (log (1 + u) - u) + u * u ∧ (1 + 1) * (log (1 + u) - u) + u * u ≤ (1 + 1) * (u * u * u) := by
  ```
- **白話翻譯**：
  - `u : Real`、`hu : 0 ≤ u`：`u` 是非負實數。
  - 結論是兩個不等式的「且」（`∧`）：`0 ≤ 2(log(1+u) − u) + u²` 以及 `2(log(1+u) − u) + u² ≤ 2u³`。
  - 兩邊除以 2：**對 `u ≥ 0`，`0 ≤ log(1 + u) − u + u²/2 ≤ u³`。**
- **證明思路**：見「數學背景」——對 `F(s) = 2(log(1+s) − s) + s²` 證明導數 `2t²/(1+t) ≥ 0`，得到下界；對 `2s³ − F(s)` 證明導數 `6t² − 2t²/(1+t) ≥ 0`，得到上界。兩者在 `s = 0` 的值都是 0。
- **Lean 證明逐段解說**：

**第一段：準備共用的事實。**

```lean
  have hd : ∀ t, 0 < t → t < u → HasDerivAt (fun s => log (1 + s)) t (inv (1 + t)) :=
    fun t h1 _ => deriv_log_one_add (by grind)
  have hc : ∀ t, 0 ≤ t → t ≤ u → ContinuousAt (fun s => log (1 + s)) t :=
    fun t h1 _ => continuousAt_of_deriv (deriv_log_one_add (by grind))
  have key : ∀ t : Real, 0 < t → (1 + t) * inv (1 + t) = 1 := fun t ht =>
    mul_inv_cancel _ (fun e => (show (0 : Real) < 1 + t by grind).2 e.symm)
  have z : log (1 + 0) = 0 := by rw [show (1 : Real) + 0 = 1 by grind, log_one]
```

- `hd`：在開區間 `(0, u)` 上 `log(1 + s)` 的導數是 `1/(1+t)`。
- `hc`：在閉區間 `[0, u]` 上 `log(1 + s)` 連續（可微 ⇒ 連續，`continuousAt_of_deriv`）。
- `key`：`(1 + t) · (1/(1 + t)) = 1`。`mul_inv_cancel` 需要「分母不為 0」，這裡用 `0 < 1 + t` 推出。（本庫把 `a < b` 定義成 `a ≤ b ∧ a ≠ b`，所以 `.2` 取出「不相等」那一半。）
- `z`：`log(1 + 0) = log 1 = 0`，等一下用來算 `F(0)`。

**第二段：下界。**用 `constructor` 把 `∧` 拆成兩個目標，先處理左邊。

```lean
  · have := monotone_of_deriv_nonneg (f := fun s => (1 + 1) * (log (1 + s) - s) + s * s)
      (f' := fun s => (1 + 1) * (inv (1 + s) - 1) + (s + s)) (a := 0) (b := u)
      (fun t h1 h2 => continuousAt_add ...)          -- 連續性（省略）
      (fun t h1 h2 => deriv_eq_of (deriv_add ...) (by grind))   -- 導數（省略）
      (fun t h1 _ => by
        -- `2(1/(1+t) − 1) + 2t = 2t²/(1+t) ≥ 0`
        have k := key t h1
        have hi : 0 < inv (1 + t) := inv_pos (by grind)
        have e : (1 + 1) * (inv (1 + t) - 1) + (t + t) = (1 + 1) * (t * t * inv (1 + t)) := by
          -- …（省略：通分計算）
        rw [e]; exact mul_nonneg (by grind) (mul_nonneg (sq_nonneg t) (le_of_lt hi)))
      0 u (le_refl 0) hu (le_refl u)
    simp only [z] at this; grind
```

- 明確指定 `f := F`、`f' := F 的導數`、區間 `[0, u]`，然後依序提供 `monotone_of_deriv_nonneg` 的三個前提：
  1. **連續**：用 `continuousAt_add`、`continuousAt_const_mul`、`continuousAt_sub`、`continuousAt_mul`、`continuousAt_id` 一層層組出來（「和、差、積、常數倍的連續函式仍連續」）。
  2. **導數**：同樣用 `deriv_add`、`deriv_const_mul`、`deriv_sub`、`deriv_mul`、`deriv_id` 組出導數，再用 `deriv_eq_of ... (by grind)` 把形式整理成 `f'`。
  3. **導數非負**：這是數學核心。式子 `e` 是「通分」：`2(1/(1+t) − 1) + 2t = 2 · t² · (1/(1+t))`。之後用 `mul_nonneg`（兩個非負數相乘仍非負）、`sq_nonneg`（`t·t ≥ 0`）和 `0 < 1/(1+t)` 收尾。
- 最後的 `0 u (le_refl 0) hu (le_refl u)` 是把結論 `∀ x y, a ≤ x → x ≤ y → y ≤ b → f x ≤ f y` 套用在 `x = 0`、`y = u`，得到 `F(0) ≤ F(u)`。
- `simp only [z] at this` 把 `F(0)` 中的 `log (1 + 0)` 換成 `0`，剩下的線性算術交給 `grind`。

**通分那一步的細節**：`e` 的內層證明是

```lean
          have : inv (1 + t) - 1 + t = t * t * inv (1 + t) := by
            have : t * t * inv (1 + t) = (t * t) * inv (1 + t) := rfl
            have h' : inv (1 + t) - 1 + t = inv (1 + t) * (1 - (1 + t) + t * (1 + t)) := by
              rw [show inv (1 + t) * (1 - (1 + t) + t * (1 + t)) = inv (1 + t) - (1 + t) * inv (1 + t)
                + t * ((1 + t) * inv (1 + t)) by grind, k]; grind
            rw [h']; grind
```

`grind` 只懂環的恆等式，不懂「`x · (1/x) = 1`」。所以作者先用 `grind` 把式子展開成含有 `(1 + t) * inv (1 + t)` 的形式，再用 `rw [..., k]` 把它換成 `1`，剩下的就是純多項式恆等式，`grind` 可以處理。這是本庫處理分式的典型手法。

**第三段：上界。**

```lean
  · have := monotone_of_deriv_nonneg (f := fun s => (1 + 1) * (s * s * s) - ((1 + 1) * (log (1 + s) - s) + s * s))
      (f' := fun s => (1 + 1) * (s * s + s * s + s * s) - ((1 + 1) * (inv (1 + s) - 1) + (s + s))) (a := 0) (b := u)
      -- …（省略：連續性與導數）
      (fun t h1 _ => by
        have k := key t h1
        have hi : 0 < inv (1 + t) := inv_pos (by grind)
        have hi1 : inv (1 + t) ≤ 1 := by
          have := inv_le_inv zero_lt_one (show (1 : Real) ≤ 1 + t by grind); rwa [LinearOrderedField.inv_one] at this
        -- `2(1/(1+t) − 1) + 2t = 2t²/(1+t) ≤ 2t² ≤ 6t²`
        -- …（省略：同樣的通分式 e、e2）
        have h3 := mul_le_mul_right hi1 (sq_nonneg t)
        rw [e2]
        have h4 : t * t * inv (1 + t) ≤ t * t := by grind
        have h5 := sq_nonneg t
        clear hd hc key z
        grind)
      0 u (le_refl 0) hu (le_refl u)
    simp only [z] at this; grind
```

- 這次的 `f` 是 `2s³ − F(s)`，導數 `f'` 寫成 `2(s² + s² + s²) − F'(s)`，即 `6s² − F'(s)`（`(s³)' = 3s²` 用乘積法則算出來就是三個 `s * s` 相加）。
- 關鍵估計：`hi1` 說 `1/(1+t) ≤ 1`（由 `inv_le_inv`：`1 ≤ 1+t` ⇒ `1/(1+t) ≤ 1/1`）；`h3`/`h4` 推出 `t²/(1+t) ≤ t²`。於是 `6t² − 2t²/(1+t) ≥ 6t² − 2t² ≥ 0`。
- `clear hd hc key z`：把用不到的假設從脈絡中刪掉，讓 `grind` 搜尋空間變小、跑得比較快（也比較不會逾時）。

### 定理：`Minilib.Log.log_one_sub_taylor`

- **Lean 敘述**：
  ```lean
  theorem log_one_sub_taylor {s : Real} (hs : 0 ≤ s) (hs2 : s + s ≤ 1) :
      -((1 + 1) * (s * s * s)) ≤ (1 + 1) * (log (1 - s) + s) + s * s ∧ (1 + 1) * (log (1 - s) + s) + s * s ≤ 0 := by
  ```
- **白話翻譯**：
  - `hs : 0 ≤ s`、`hs2 : s + s ≤ 1`：也就是 `0 ≤ s ≤ 1/2`。
  - 結論：`−2s³ ≤ 2(log(1 − s) + s) + s² ≤ 0`。
  - 除以 2：**對 `0 ≤ s ≤ 1/2`，`−s³ ≤ log(1 − s) + s + s²/2 ≤ 0`。**
- **證明思路**：令 `G(r) = 2(log(1 − r) + r) + r²`，`G(0) = 0`，`G'(t) = −2t²/(1−t)`。因 `0 ≤ 1/(1−t) ≤ 2`，`−4t² ≤ G'(t) ≤ 0`。
  - 下界：`G(r) + 2r³` 的導數 `≥ −4t² + 6t² ≥ 0`。
  - 上界：`−G` 的導數 `≥ 0`。
- **Lean 證明逐段解說**：

**第一段：把共用的東西先抽出來。**這個證明比上一個整理得更好：把通分恆等式、`G` 的連續性與導數都先寫成 `have`，兩個方向共用。

```lean
  -- `2(1 − 1/(1−t) + t) = −2t²/(1−t)`
  have eD : ∀ t : Real, t + t ≤ 1 → (1 + 1) * (-inv (1 - t) + 1) + (t + t) = -((1 + 1) * (t * t * inv (1 - t))) :=
    -- …（省略：與上一個定理相同的通分技巧）
  have hcg : ∀ t, 0 ≤ t → t ≤ s → ContinuousAt (fun r => (1 + 1) * (log (1 - r) + r) + r * r) t := -- …
  have hdg : ∀ t, 0 < t → t < s → HasDerivAt (fun r => (1 + 1) * (log (1 - r) + r) + r * r) t
      ((1 + 1) * (-inv (1 - t) + 1) + (t + t)) := -- …
```

- `eD`：導數 `G'(t)` 的通分結果 `= −2 t² (1/(1−t))`。
- `hcg`、`hdg`：`G` 在 `[0, s]` 連續、在 `(0, s)` 可微且導數為 `2(−1/(1−t) + 1) + 2t`。

**第二段：`1/(1 − t)` 的上下界。**

```lean
  have hinv : ∀ t : Real, 0 ≤ t → t + t ≤ 1 → 0 ≤ inv (1 - t) ∧ inv (1 - t) ≤ 1 + 1 := fun t h0 ht => by
    have hp : (0 : Real) < 1 - t := by grind
    refine ⟨le_of_lt (inv_pos hp), Classical.byContradiction fun h => ?_⟩
    have k : (1 - t) * inv (1 - t) = 1 := mul_inv_cancel _ (fun e => hp.2 e.symm)
    have := mul_lt_mul_right (lt_of_not_ge h) hp
    grind
```

- 非負：正數的倒數為正（`inv_pos`）。
- `≤ 2`：用**反證法**（`Classical.byContradiction`）。假設 `1/(1−t) > 2`，兩邊乘以正數 `1 − t` 得 `1 > 2(1 − t)`，即 `2t > 1`，與 `t + t ≤ 1` 矛盾——最後這步交給 `grind`。

**第三段：下界（`G(s) ≥ −2s³`）。**

```lean
  · have := monotone_of_deriv_nonneg (f := fun r => (1 + 1) * (log (1 - r) + r) + r * r + (1 + 1) * (r * r * r))
      (f' := fun t => (1 + 1) * (-inv (1 - t) + 1) + (t + t) + (1 + 1) * (t * t + t * t + t * t)) (a := 0) (b := s)
      -- …（省略：連續性與導數，直接用 hcg、hdg 加上 2r³ 的部分）
      (fun t h1 h2 => by
        rw [eD t (by grind)]
        obtain ⟨i0, i2⟩ := hinv t (le_of_lt h1) (by grind)
        have := mul_le_mul_right i2 (sq_nonneg t)
        have := sq_nonneg t
        clear hd hc hcg hdg eD hinv
        grind)
      0 s (le_refl 0) hs (le_refl s)
    simp only [z] at this; grind
```

把導數改寫成 `−2t²·(1/(1−t)) + 6t²`，再用 `1/(1−t) ≤ 2` 得 `t²·(1/(1−t)) ≤ 2t²`，所以導數 `≥ −4t² + 6t² ≥ 0`。

**第四段：上界（`G(s) ≤ 0`）。**對 `−G` 套用 `monotone_of_deriv_nonneg`，連續性與導數直接用 `continuousAt_neg (hcg ...)`、`deriv_neg (hdg ...)`；導數非負是因為 `t²·(1/(1−t)) ≥ 0`（`mul_nonneg (sq_nonneg t) i0`）。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `Log.deriv_log_one_add` | `u > −1` 時 `log(1 + s)` 在 `u` 的導數是 `1/(1 + u)` | 連鎖律 `deriv_comp` 結合 `deriv_log`，`deriv_eq_of` + `grind` 整理形式 |
| `Log.deriv_log_one_sub` | `s < 1` 時 `log(1 − t)` 在 `s` 的導數是 `−1/(1 − s)` | 同上，內層改用 `deriv_sub` |

## 本章值得注意的 Lean 寫法

- **具名引數 `(f := ...)`、`(a := 0)`**：呼叫 `monotone_of_deriv_nonneg` 時，直接指定隱式參數 `f`、`f'`、`a`、`b` 的值。因為 `f` 是一個 `fun` 式子，Lean 很難自己猜出來，明確寫出比較穩。`deriv_comp (g := log)` 也是同樣用法。
- **`fun t h1 _ => ...`**：用 lambda 直接寫出「對所有 `t`，若 `0 < t` 且 `t < u` 則……」的證明；用不到的假設以 `_` 略過。
- **`constructor` 加上 `·`**：把 `A ∧ B` 拆成兩個目標，每個目標用一個 `·` 開頭的區塊處理。
- **`show ... by grind` 搭配 `rw`**：`rw [show X = Y by grind, k]` 先臨時證明一條等式 `X = Y` 並拿來改寫，再用 `k` 繼續改寫。這是「`grind` 不懂除法，就先展開成乘以 `inv`，再手動消掉」的固定套路。
- **`rwa [...] at this`**：`rw ... at this` 之後再 `exact this`（`rw` + `assumption`）。
- **`clear hd hc key z`**：從脈絡中刪除假設。這不是數學上需要的步驟，而是讓自動化 tactic `grind` 少看一些東西、比較快成功。
- **`Classical.byContradiction fun h => ?_`**：反證法；`?_` 表示「這裡留一個洞，下面的 tactic 繼續補」。搭配 `refine ⟨..., ...⟩` 同時處理 `∧` 的兩邊。
- **`obtain ⟨i0, i2⟩ := hinv ...`**：把一個「且」的證明拆成兩個名字。
- **`hp.2`**：本庫在第 4 章（`Order`）把 `a < b` 定義成「`a ≤ b ∧ a ≠ b`」，所以 `.2` 取出「`a ≠ b`」那一半。

## 小結

本章用「`f(0) = 0` 且 `f' ≥ 0` ⇒ `f ≥ 0`」的手法，四次套用 `monotone_of_deriv_nonneg`，證明了 `log(1 + u)` 與 `log(1 − s)` 在二次 Taylor 多項式附近的誤差都不超過三次方。整章的技術重點在於「如何讓只懂多項式的 `grind` 處理 `1/(1+t)` 這種分式」。這兩個估計直接被第 192 章（`LocalLimit`，局部極限定理）引用（`import Minilib.LogTaylor`），用來展開二項係數的對數。
