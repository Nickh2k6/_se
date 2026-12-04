# 第 192 章　LocalLimit：局部極限定理（de Moivre–Laplace，對數形式）

> 原始檔：`Minilib/LocalLimit.lean`（約 320 行）　依賴：`BinomLog`（第 191 章）、`LogTaylor`（第 190 章）　新增公理：無（本層零公理，用到的實數完備性是透過 Stirling 公式等間接取得）

## 本章重點

這章證明了機率論史上最早的「常態近似」之一——**局部極限定理**（local limit theorem，又稱 de Moivre–Laplace 定理的局部版）：丟 `n` 次正面機率為 `p` 的硬幣，恰好得到 `k` 次正面的機率 `P(k)`，在 `k` 離平均 `np` 不太遠時，近似於常態分布的密度

```
P(k) ≈ 1/√(2π n p q) · exp(−(k − np)² / (2npq))      （q = 1 − p）
```

本庫證明的是它的**對數形式**，而且是**一致**的（uniform，同一個門檻 `N0` 對範圍內所有 `k` 都有效）。招牌定理是 `Log.local_limit`；它背後有兩個關鍵引理：純代數的誤差估計 `Log.llt_alg`，和「所有條件都明列」的逐點版 `Log.llt_pointwise`。這是下兩章中央極限定理（第 193、194 章 `CLTPrep`、`CLT`）的基石。

## 數學背景

### 定理在說什麼

記 `q = 1 − p`、`d = k − np`（`k` 偏離平均值多少）。對 `P(k)` 取對數再乘 2，常態近似等價於

```
2 log P(k) ≈ −log(2π) − log n − log p − log q − d²/(npq)
```

本章證明：對任意給定的 `B ≥ 0` 和誤差 `ε > 0`，存在 `N0`，使得只要 `n ≥ N0`、`0 ≤ k ≤ n`、`d² ≤ B n`（也就是 `|k − np| ≤ √(Bn)`，偏離不超過「幾個標準差」），就有

```
| 2 log P(k) + log(2π) + log n + log p + log q + d²/(npq) | ≤ ε
```

`d² ≤ Bn` 這個範圍很自然：二項分布的標準差是 `√(npq)`，所以 `|d| ≤ √(Bn)` 就是「在平均值附近若干個標準差內」。

### 紙筆證明的骨架

1. **代入 `u`、`v`**：令 `u = d/(np)`、`v = d/(nq)`。則
   `k = np(1 + u)`、`n − k = nq(1 − v)`，而且 `d(u + v) = d²/(np) + d²/(nq) = d²/(npq)`（因為 `1/p + 1/q = 1/(pq)`）。
2. **第 191 章的分解**：`2 log P = Dₙ − D_k − D_{n−k} + (2n+1) log n − (2k+1) log k − (2(n−k)+1) log(n−k) + 2k log p + 2(n−k) log q`。把 `log k = log n + log p + log(1+u)`、`log(n−k) = log n + log q + log(1−v)` 代入，得到
   ```
   2 log P = Dₙ − D_k − D_{n−k} − log n − log p − log q − (2k+1) log(1+u) − (2(n−k)+1) log(1−v)
   ```
3. **Stirling（第 189 章）**：`n`、`k`、`n − k` 都夠大時，三個 `D` 都接近 `log(2π)`，所以 `Dₙ − D_k − D_{n−k} ≈ −log(2π)`。
4. **Taylor（第 190 章）**：`2 log(1+u) = 2u − u² + r₁`，`2 log(1−v) = −2v − v² + r₂`，其中 `|r₁| ≤ 2w u²`、`|r₂| ≤ 2w v²`（`|u|, |v| ≤ w ≤ 1/2`）。
5. **代數抵消**：把 4 代入 2，主要項會精確地抵消成 `−d(u+v)`，剩下的誤差被 `(8β + 8γ + 9)·w` 控制，其中 `β ≥ du`、`γ ≥ dv`。只要 `w` 夠小，誤差就小。
6. **選參數**：給定 `ε`，取 `w`、`δ` 夠小，再取 `N0` 夠大讓上述所有條件都成立。

步驟 5 是本章最「純代數」的部分（`llt_alg`），步驟 6 是最「分析」的部分（`local_limit`）。

## 定義與符號

本章唯一的新定義是二項機率：

```lean
/-- 二項機率 `C(n,k) pᵏ (1−p)ⁿ⁻ᵏ`。 -/
noncomputable def binomP (p : Real) (n k : Nat) : Real :=
  natCast (Binomial.choose n k) * npow p k * npow (1 - p) (n - k)
```

- `p : Real`：每次成功的機率。
- `n k : Nat`：總次數與成功次數。
- 值就是 `C(n,k) · pᵏ · (1−p)ⁿ⁻ᵏ`。`noncomputable` 表示這個定義用到實數運算，Lean 無法真的「算出」數值（實數在本庫是公理化的）。

其他沿用的符號：

- `Dm m`（第 189 章）：`2 log(m!) − (2m+1) log m + 2m`；`stirD n = Dm (n+1)`；定理 `stirling : SeqTendsTo stirD (log (pi + pi))`，即 `Dm m → log(2π)`。
- `SeqTendsTo u L`（第 17 章 `Sequence`）：`∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → abs (u n - L) < ε`。
- `LinearOrderedField.abs x`（第 4 章 `Order`）：絕對值，定義為 `if 0 ≤ x then x else -x`。
- `archimedean`（第 12 章 `Real`）：對任意實數 `x`，存在自然數 `n` 使 `x < n`（阿基米德性質）。

## 招牌定理精講

### 定理：`Minilib.Log.llt_alg`（局部極限定理的代數核心）

- **Lean 敘述**：
  ```lean
  theorem llt_alg {N p q d u v K w β γ r₁ r₂ : Real}
      (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hN : 0 < N) (hu : N * p * u = d) (hv : N * q * v = d)
      (hK : K = N * p + d)
      (hw : 0 ≤ w) (hw2 : w + w ≤ 1) (hu1 : -w ≤ u) (hu2 : u ≤ w) (hv1 : -w ≤ v) (hv2 : v ≤ w)
      (hβ : d * u ≤ β) (hγ : d * v ≤ γ)
      (hr1 : -((1 + 1) * w * (u * u)) ≤ r₁ ∧ r₁ ≤ (1 + 1) * w * (u * u))
      (hr2 : -((1 + 1) * w * (v * v)) ≤ r₂ ∧ r₂ ≤ (1 + 1) * w * (v * v)) :
      -((8 * β + 8 * γ + 9) * w) ≤ ((K + K + 1) * ((u + u) - u * u + r₁)
          + ((N - K) + (N - K) + 1) * (-(v + v) - v * v + r₂)) - (1 + 1) * (d * (u + v)) ∧
        ((K + K + 1) * ((u + u) - u * u + r₁)
          + ((N - K) + (N - K) + 1) * (-(v + v) - v * v + r₂)) - (1 + 1) * (d * (u + v)) ≤ (8 * β + 8 * γ + 9) * w := by
  ```
- **白話翻譯**：這是一個**完全不含 `log`、不含極限**的實數不等式。
  - `N, p, q`：`N > 0`、`p, q > 0`、`p + q = 1`（`N` 之後會代入 `n`）。
  - `d, u, v, K`：`Npu = d`、`Nqv = d`、`K = Np + d`（`K` 之後會代入 `k`，`d = k − np`）。
  - `w`：`0 ≤ w ≤ 1/2`，且 `|u| ≤ w`、`|v| ≤ w`。
  - `β, γ`：`du ≤ β`、`dv ≤ γ` 的上界。
  - `r₁, r₂`：Taylor 誤差，`|r₁| ≤ 2wu²`、`|r₂| ≤ 2wv²`。
  - 結論：令 `E = (2K+1)(2u − u² + r₁) + (2(N−K)+1)(−2v − v² + r₂) − 2d(u+v)`，則 `|E| ≤ (8β + 8γ + 9)·w`。
- **證明思路**：
  1. 因為 `K = Np(1+u)`、`N − K = Nq(1−v)`，把 `E` 展開會發現大項全部抵消，只剩
     ```
     E = −2(du)u + 2(dv)v + (2u − u² − 2v − v²) + (2K+1) r₁ + (2(N−K)+1) r₂
     ```
  2. 逐項估計：
     - `|2(du)u| ≤ 2βw`、`|2(dv)v| ≤ 2γw`（因為 `0 ≤ du ≤ β`、`|u| ≤ w`）。
     - `|2u − u² − 2v − v²| ≤ 4w + 2w² ≤ 5w`（因為 `w² ≤ w/2`）。
     - `(2K+1)u² = 2du + 2(du)u + u² ≤ 2β + β + 1 = 3β + 1`，所以 `|(2K+1) r₁| ≤ 2w(3β + 1)`；同理 `|(2(N−K)+1) r₂| ≤ 2w(3γ + 1)`。
  3. 加總：`(2β + 2γ + 5 + 6β + 2 + 6γ + 2)·w = (8β + 8γ + 9)·w`。
- **Lean 證明逐段解說**：

**第一段：基本關係。**

```lean
  have hdu : d * u = N * p * (u * u) := by rw [← hu]; grind
  have hdv : d * v = N * q * (v * v) := by rw [← hv]; grind
  have hdu0 : 0 ≤ d * u := by rw [hdu]; exact mul_nonneg (le_of_lt (mul_pos hN hp)) (sq_nonneg u)
  have hdv0 : 0 ≤ d * v := by rw [hdv]; exact mul_nonneg (le_of_lt (mul_pos hN hq)) (sq_nonneg v)
  have hNK : N - K = N * q - d := by rw [hK]; have : N = N * (p + q) := by rw [hpq, mul_one]
                                     grind
```

`du = Np·u² ≥ 0`、`dv = Nq·v² ≥ 0`（重要：`d` 和 `u`、`v` 同號，所以乘積非負），`N − K = Nq − d`。

**第二段：展開成誤差項（步驟 1）。**

```lean
  have hE : ((K + K + 1) * ((u + u) - u * u + r₁) + ((N - K) + (N - K) + 1) * (-(v + v) - v * v + r₂))
      - (1 + 1) * (d * (u + v))
      = -((1 + 1) * ((d * u) * u)) + (1 + 1) * ((d * v) * v) + ((u + u) - u * u - (v + v) - v * v)
        + (K + K + 1) * r₁ + ((N - K) + (N - K) + 1) * r₂ := by
    have e1 : N * p * u * u = d * u := by rw [hu]
    have e2 : N * q * v * v = d * v := by rw [hv]
    rw [hNK]; rw [hK]; grind
  rw [hE]
```

代入 `K` 與 `N − K` 後，剩下是多項式恆等式（加上 `e1`、`e2` 兩個等式），交給 `grind`。

**第三段：各項的界（步驟 2）。**

```lean
  obtain ⟨t1a, t1b⟩ := prod_bound hdu0 hβ hu1 hu2 hw
  obtain ⟨t2a, t2b⟩ := prod_bound hdv0 hγ hv1 hv2 hw
  have sq_le : ∀ x : Real, -w ≤ x → x ≤ w → x * x ≤ w * w := -- …（省略：分 x ≥ 0、x ≤ 0 兩種情形）
  have huu := sq_le u hu1 hu2
  have hvv := sq_le v hv1 hv2
  have hww : w * w + w * w ≤ w := by have := mul_le_mul_right hw2 hw; grind
```

- `prod_bound`（本章的小引理）：若 `0 ≤ a ≤ c`、`|b| ≤ w`，則 `|ab| ≤ cw`。用在 `a = du`、`b = u` 得 `|(du)u| ≤ βw`。
- `sq_le`：`|x| ≤ w ⇒ x² ≤ w²`。
- `hww`：`2w² ≤ w`（由 `2w ≤ 1`）。

```lean
  have hA1 : (K + K + 1) * (u * u) = (1 + 1) * (d * u) + (1 + 1) * ((d * u) * u) + u * u := by
    rw [hK]; have := hdu; grind
  -- …（省略：hA2 同理、hK0/hNK0：2K+1 ≥ 0 與 2(N−K)+1 ≥ 0）
  have bβ : β * w + β * w ≤ β := by have := mul_le_mul_right hw2 hβ0; grind
  have hA1b : (K + K + 1) * (u * u) ≤ 3 * β + 1 := by rw [hA1]; grind
```

這裡實作了「`(2K+1)u² ≤ 3β + 1`」：`2du ≤ 2β`、`2(du)u ≤ 2βw ≤ β`、`u² ≤ w² ≤ 1`。

**第四段：`|(2K+1) r₁| ≤ 2w·(3β+1)` 並收尾。**

```lean
  have c1 := mul_le_mul_right hr1.2 hK0
  have c2 := mul_le_mul_right hr1.1 hK0
  -- …（省略：c3、c4 對 r₂；d1、d2 把 hA1b、hA2b 乘上 2w）
  have e1 : (1 + 1) * w * (u * u) * (K + K + 1) = (K + K + 1) * (u * u) * ((1 + 1) * w) := by grind
  -- …（省略：e2、e3、e4 同樣是交換乘法順序）
  rw [e1] at c1; rw [e3] at c2; rw [e2] at c3; rw [e4] at c4
  constructor <;> grind
```

`r₁` 的上下界乘上非負數 `2K+1`，得到 `|(2K+1)r₁| ≤ (2K+1)u²·2w`；`e1`～`e4` 只是把乘積重新排列成與 `d1`、`d2` 一致的形狀，讓 `grind` 看得出可以串接。最後 `constructor <;> grind` 同時證明上下界——此時所有需要的線性不等式都已經在脈絡中了。

> 這種「先手動把所有非線性的乘積不等式準備好，最後讓 `grind` 做線性組合」的寫法，是本庫證明複雜不等式的標準流程。`grind` 擅長線性算術，但不會自己想到「把不等式兩邊乘以 `2K+1`」。

### 定理：`Minilib.Log.llt_pointwise`（逐點版）

- **Lean 敘述**：
  ```lean
  theorem llt_pointwise {n k : Nat} (hk : k ≤ n) {p u v w δ β γ L : Real} (hp : 0 < p) (hq : 0 < 1 - p)
      (hn : (0 : Real) < natCast n)
      (hu : natCast n * p * u = natCast k - natCast n * p) (hv : natCast n * (1 - p) * v = natCast k - natCast n * p)
      (hw : 0 ≤ w) (hw2 : w + w ≤ 1) (hu1 : -w ≤ u) (hu2 : u ≤ w) (hv1 : -w ≤ v) (hv2 : v ≤ w)
      (hβ : (natCast k - natCast n * p) * u ≤ β) (hγ : (natCast k - natCast n * p) * v ≤ γ)
      (hD1 : LinearOrderedField.abs (Dm n - L) < δ) (hD2 : LinearOrderedField.abs (Dm k - L) < δ)
      (hD3 : LinearOrderedField.abs (Dm (n - k) - L) < δ) :
      LinearOrderedField.abs ((1 + 1) * ((1 + 1) * log (binomP p n k) + (L + log (natCast n) + log p + log (1 - p))
        + (natCast k - natCast n * p) * (u + v))) ≤ (1 + 1) * (3 * δ) + (8 * β + 8 * γ + 9) * w := by
  ```
- **白話翻譯**：把 `llt_alg` 的所有前提換成具體的 `n, k, p`，再加上「三個 `D` 都在 `L` 的 `δ` 範圍內」（`hD1`～`hD3`；之後 `L` 會是 `log(2π)`），則
  `2·|2 log P(k) + L + log n + log p + log q + d(u+v)| ≤ 6δ + (8β + 8γ + 9)w`。
  這還不是極限敘述，只是「條件都給定時的明確誤差界」。
- **證明思路**：步驟 2 的展開（`two_log_binom_expand`）+ 步驟 4 的 Taylor 誤差（`taylor_r`）+ 步驟 5 的代數（`llt_alg`）+ 三角不等式處理 `D` 的部分。
- **Lean 證明逐段解說**：

```lean
  have hK : natCast k = natCast n * p * (1 + u) := by grind
  have hNK : natCast n - natCast k = natCast n * (1 - p) * (1 - v) := by grind
  have hexp := two_log_binom_expand hk hp hq hn (by grind) (by grind) hK hNK
  unfold binomP; rw [hexp]
  have r1 := taylor_r hw2 hu1 hu2
  have r2 := taylor_r (u := -v) hw2 (by grind) (by grind)
  -- …（省略：把 r2 整理成 log(1 − v) 的形式 hr2）
  have hal := llt_alg (N := natCast n) (p := p) (q := 1 - p) (d := natCast k - natCast n * p) (K := natCast k)
    (u := u) (v := v) (w := w) (β := β) (γ := γ) hp hq (by grind) hn hu hv (by grind) hw hw2 hu1 hu2 hv1 hv2 hβ hγ
    r1 hr2
```

- 先用 `two_log_binom_expand` 把 `2 log P` 換成步驟 2 的形式。
- `taylor_r` 給出 `|2(log(1+u) − u) + u²| ≤ 2wu²`；對 `−v` 再用一次就得到 `log(1 − v)` 的版本。
- 把這些全部餵給 `llt_alg`，得到 `hal`。

```lean
  have e1 : (1 + 1) * log (1 + u) = (u + u) - u * u + ((1 + 1) * (log (1 + u) - u) + u * u) := by grind
  have e2 : (1 + 1) * log (1 - v) = -(v + v) - v * v + ((1 + 1) * (log (1 - v) + v) + v * v) := by grind
  generalize (1 + 1) * (log (1 + u) - u) + u * u = R1 at *
  generalize (1 + 1) * (log (1 - v) + v) + v * v = R2 at *
  have key : (1 + 1) * ((Dm n - Dm k - Dm (n - k) - log (natCast n) - log p - log (1 - p)
      -- …（省略：左邊其餘部分）
      = (1 + 1) * ((Dm n - L) - (Dm k - L) - (Dm (n - k) - L))
        - ((natCast k + natCast k + 1) * ((u + u) - u * u + R1)
          + ((natCast n - natCast k) + (natCast n - natCast k) + 1) * (-(v + v) - v * v + R2)
          - (1 + 1) * ((natCast k - natCast n * p) * (u + v))) := by
    -- …（省略）
  rw [key]
  grind [LinearOrderedField.abs]
```

- `generalize` 把 Taylor 誤差整個換成變數 `R1`、`R2`，避免 `grind` 去拆 `log`。
- `key` 把要估計的量重組成「`2·(三個 D 誤差的組合)` 減去 `llt_alg` 裡的 `E`」。
- 最後 `grind [LinearOrderedField.abs]`：把 `abs` 的定義（`if 0 ≤ x then x else -x`）交給 `grind` 展開，它會自己分情形處理絕對值。

### 定理：`Minilib.Log.local_limit`（局部極限定理，一致版）

- **Lean 敘述**：
  ```lean
  theorem local_limit {p : Real} (hp : 0 < p) (hq : 0 < 1 - p) {B : Real} (hB : 0 ≤ B) {ε : Real} (hε : 0 < ε) :
      ∃ N0 : Nat, ∀ n k, N0 ≤ n → k ≤ n →
        (natCast k - natCast n * p) * (natCast k - natCast n * p) ≤ B * natCast n →
        LinearOrderedField.abs ((1 + 1) * log (binomP p n k) + (log (pi + pi) + log (natCast n) + log p + log (1 - p))
          + (natCast k - natCast n * p) * ((natCast k - natCast n * p) * inv (natCast n * p)
            + (natCast k - natCast n * p) * inv (natCast n * (1 - p)))) ≤ ε := by
  ```
- **白話翻譯**：
  - `0 < p < 1`，`B ≥ 0`，`ε > 0`。
  - 存在 `N0`，使得對所有 `n ≥ N0`、`k ≤ n`，只要 `(k − np)² ≤ Bn`，就有
    `|2 log P(k) + log(2π) + log n + log p + log q + d·(d/(np) + d/(nq))| ≤ ε`。
  - 其中 `d·(d/(np) + d/(nq)) = d²/(npq)`。
  - 一句話：**在 `|k − np| ≤ √(Bn)` 的範圍內，`2 log P(k)` 一致地趨近於 `−log(2πnpq) − (k−np)²/(npq)`。**
- **證明思路**（參數的選法）：
  1. 令 `e = min(ε, 1)`。
  2. 令 `C = 8B/p + 8B/q + 9`，`w = e/(2C)`（所以 `Cw = e/2`，且 `w ≤ 1/2`）。
  3. 令 `δ = e/12`（所以 `6δ = e/2`），由 Stirling 公式取 `M` 使 `j ≥ M+1` 時 `|Dⱼ − log(2π)| < δ`。
  4. 用阿基米德性質取 `N0` 大於以下所有門檻的和：`M+1`、`2(M+1)/p`、`2(M+1)/q`、`B/(p²w²)`、`B/(q²w²)`。
  5. 對 `n ≥ N0`：
     - `u_bounds` 推出 `|u|, |v| ≤ w`，以及 `du ≤ B/p =: β`、`dv ≤ B/q =: γ`。
     - `nat_ge_of` 推出 `k ≥ M+1`、`n − k ≥ M+1`（因為 `k = np(1+u) ≥ np/2`）。
     - 套用 `llt_pointwise`：`2|X| ≤ 6δ + Cw = e/2 + e/2 = e`，所以 `|X| ≤ e/2 ≤ ε`。
- **Lean 證明逐段解說**：

**第一段：選 `e`、`C`、`w`、`δ`。**

```lean
  obtain ⟨e, he0, heε, he1⟩ : ∃ e : Real, 0 < e ∧ e ≤ ε ∧ e ≤ 1 := by
    rcases le_total ε 1 with h | h
    · exact ⟨ε, hε, le_refl ε, h⟩
    · exact ⟨1, zero_lt_one, h, le_refl 1⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (B * inv p) + 8 * (B * inv (1 - p)) + 9 := ⟨_, rfl⟩
  -- …（省略：C ≥ 9 > 0）
  obtain ⟨w, hw⟩ : ∃ w, w = e * inv (C + C) := ⟨_, rfl⟩
  -- …（省略：w > 0、C·w + C·w = e、w + w ≤ 1）
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = e * inv 12 := ⟨_, rfl⟩
  -- …（省略：δ > 0、12δ = e）
```

`obtain ⟨C, hC⟩ : ∃ C, C = ... := ⟨_, rfl⟩` 是「給一個長式子取名字」的技巧：引入新變數 `C` 和等式 `hC`，之後可以把 `C` 當成不透明的數使用，需要時再 `rw [hC]` 展開。

**第二段：Stirling 與阿基米德。**

```lean
  obtain ⟨M, hM⟩ := stirling δ hδ0
  have hD : ∀ j, M + 1 ≤ j → LinearOrderedField.abs (Dm j - log (pi + pi)) < δ := fun j hj => by
    have := hM (j - 1) (by omega); rwa [stirD_eq, show j - 1 + 1 = j by omega] at this
  obtain ⟨N0, hN0⟩ := archimedean (natCast (M + 1) + (natCast (M + 1) + natCast (M + 1)) * inv p
    + (natCast (M + 1) + natCast (M + 1)) * inv (1 - p) + B * inv (p * p * (w * w))
    + B * inv ((1 - p) * (1 - p) * (w * w)) + 1)
  refine ⟨N0, fun n k hn hk hd => ?_⟩
```

- `stirling` 是一個 `SeqTendsTo` 敘述，直接套用 `δ` 就得到 `M`。因為 `stirD n = Dm (n+1)`，所以 `hD` 把下標平移一格。
- `archimedean` 取一個比所有門檻**之和**還大的自然數 `N0`。因為每個門檻都非負（`t1`～`t5`），`n ≥ N0` 就同時大於每一個門檻。

**第三段：定義 `u`、`v` 並驗證所有前提。**

```lean
  obtain ⟨u, hu⟩ : ∃ u, u = (natCast k - natCast n * p) * inv (natCast n * p) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (natCast k - natCast n * p) * inv (natCast n * (1 - p)) := ⟨_, rfl⟩
  rw [← hu, ← hv]
  -- …（省略：hu' : n·p·u = d、hv' : n·q·v = d、hT4/hT5 門檻）
  obtain ⟨⟨hu1, hu2⟩, hβ⟩ := u_bounds hN hp hw0 hu' hd hT4
  obtain ⟨⟨hv1, hv2⟩, hγ⟩ := u_bounds hN hq hw0 hv' hd' hT5
  -- …（省略：hT2/hT3 門檻、hk1 : k = n·p·(1 + u)）
  have hkM : M + 1 ≤ k := nat_ge_of hp (u := u) hk1 hw2 hu1 hT2
  have hnk : M + 1 ≤ n - k := by
    refine nat_ge_of hq (N := natCast n) (u := -v) (w := w) ?_ hw2 (by grind) hT3
    -- …（省略）
  have hnM : M + 1 ≤ n := by omega
```

- `u_bounds`：由 `d² ≤ Bn` 與 `n ≥ B/(p²w²)` 推出 `|u| ≤ w` 與 `du ≤ B/p`。
- `nat_ge_of`：由 `k = np(1+u)`、`u ≥ −1/2`、`n ≥ 2(M+1)/p` 推出 `k ≥ M+1`。`n − k` 同理（用 `−v`）。
- 證明門檻時常見 `clear ... ; grind`：先清掉不需要的假設再交給 `grind`。

**第四段：套用逐點版並收尾。**

```lean
  have main := llt_pointwise hk hp hq hN hu' hv' (le_of_lt hw0) hw2 hu1 hu2 hv1 hv2 hβ hγ
    (hD n hnM) (hD k hkM) (hD (n - k) hnk)
  rw [← hC] at main
  have habs : ∀ x : Real, LinearOrderedField.abs ((1 + 1) * x) = (1 + 1) * LinearOrderedField.abs x := fun x => by
    rw [LinearOrderedField.abs_mul, abs_of_nonneg (by grind : (0 : Real) ≤ 1 + 1)]
  rw [habs] at main
  grind
```

`main` 說 `2|X| ≤ 6δ + Cw`；`habs` 把 `|2X|` 改寫成 `2|X|`；配合 `12δ = e`、`2Cw = e`、`e ≤ ε`，`grind` 推出 `|X| ≤ ε`。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `Log.prod_bound` | `0 ≤ a ≤ c`、`−w ≤ b ≤ w`、`w ≥ 0` ⇒ `−cw ≤ ab ≤ cw` | 三次 `mul_le_mul_right` 後 `constructor <;> grind` |
| `Log.taylor_r` | `|u| ≤ w ≤ 1/2` ⇒ `|2(log(1+u) − u) + u²| ≤ 2wu²` | 依 `u` 的正負分別套用第 190 章的 `log_one_add_taylor`／`log_one_sub_taylor`（`s := −u`），再用 `|u|³ ≤ w·u²` |
| `Log.natCast_sub'` | `k ≤ n` ⇒ `natCast (n − k) = natCast n − natCast k` | 用 `natCast_add (n − k) k` 再移項 |
| `Log.two_log_binom_expand` | `k = np(1+u)`、`n − k = nq(1−v)` 時，`2 log P = Dₙ − D_k − D_{n−k} − log n − log p − log q − (2k+1) log(1+u) − (2(n−k)+1) log(1−v)` | 第 191 章 `two_log_binom` + `log_mul` 拆開 `log k`、`log(n−k)` + `grind` |
| `Log.binomP`（def） | 二項機率 `C(n,k) pᵏ (1−p)ⁿ⁻ᵏ` | 定義 |
| `Log.eq_inv_of_mul` | `c > 0`、`x·c = 1` ⇒ `x = 1/c` | 乘上 `c·(1/c) = 1` 再用結合律 |
| `Log.u_bounds` | `Ncu = d`、`d² ≤ BN`、`N ≥ B/(c²w²)` ⇒ `|u| ≤ w` 且 `du ≤ B/c` | 先證 `u²(Nc)² ≤ w²(Nc)²` 消去得 `u² ≤ w²`，再反證 `|u| ≤ w`；`du = d²/(Nc) ≤ B/c` |
| `Log.nat_ge_of` | `k = Nc(1+u)`、`u ≥ −w ≥ −1/2`、`N ≥ 2m/c` ⇒ `m ≤ k` | 反證：若 `k < m`，則 `Nc(1+u) ≥ Nc/2 ≥ m > k`，矛盾 |

## 本章值得注意的 Lean 寫法

- **`obtain ⟨x, hx⟩ : ∃ x, x = 式子 := ⟨_, rfl⟩`**：「為長式子取名」的技巧。好處是之後 `grind` 會把 `x` 當作一個原子變數，不會去展開裡面的 `inv`、`log`。
- **`generalize 式子 = R at *`**：類似的目的，把脈絡與目標中所有出現的某個式子換成新變數。
- **`constructor <;> grind`**：`<;>` 表示「對前一個 tactic 產生的**每一個**目標都執行後面的 tactic」。這裡把 `A ∧ B` 拆成兩個目標後，兩個都用 `grind`。
- **具名引數 `(N := natCast n) (q := 1 - p) ...`**：呼叫 `llt_alg` 這種有十幾個隱式參數的定理時，明確指定每個參數，避免 Lean 猜錯。
- **`grind [LinearOrderedField.abs]`**：把一個定義（這裡是 `abs`）當成提示傳給 `grind`，讓它展開定義並自動分情形。
- **`clear h1 h2 ...; grind`**：刪除不相干的假設以加速 `grind`。本章大量使用，是處理「脈絡中假設太多」時的實務技巧。
- **`Classical.byContradiction fun h => ?_`**：反證法（`u_bounds`、`nat_ge_of`）。
- **`refine ⟨⟨?_, ?_⟩, ?_⟩`**：一次留下多個洞，再用 `·` 分別填。
- **`stirling δ hδ0`**：`SeqTendsTo` 是一個 `∀ ε, 0 < ε → ∃ N, ...` 的命題，所以可以像函式一樣直接「餵」`ε` 和它是正數的證明進去。

## 小結

本章把第 189 章的 Stirling 公式、第 190 章的 `log` Taylor 估計與第 191 章的對數分解組合起來，證明了二項機率的局部極限定理：在 `|k − np| ≤ √(Bn)` 的範圍內，`2 log P(k)` 一致地接近 `−log(2πnpq) − (k−np)²/(npq)`。證明的核心技術是「把分析問題化成一個純代數不等式（`llt_alg`），再用 `ε`-`N` 的參數選取收尾」。這個結果被第 193 章（`CLTPrep`）匯入，繼續往中央極限定理推進。
