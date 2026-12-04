# 第 145 章　FejerKernel：Dirichlet 核與 Fejér 核

> 原始檔：`Minilib/FejerKernel.lean`（約 109 行）　依賴：`FourierOrtho`（第 140 章）、`Polar`（第 66 章）　新增公理：無

## 本章重點

本章研究 Fourier 分析（傅立葉分析，把函數拆成許多 sin、cos 波疊加的理論）裡兩個最基本的「核」（kernel，可以想成用來做加權平均的權重函數）：

- **Dirichlet 核** `Dₙ(x) = ½ + cos x + cos 2x + ⋯ + cos nx`。招牌定理 `dirichlet_closed` 給出它的**閉式**（closed form，不用 `⋯` 的公式）：`2 sin(x/2)·Dₙ(x) = sin((n + ½)x)`。
- **Fejér 核**（本章處理的是 Dirichlet 核的累加和 `D₀ + D₁ + ⋯ + D_{N−1}`）。招牌定理 `fejer_closed` 給出 `(2 sin(x/2))²·∑_{n<N} Dₙ(x) = 1 − cos Nx`，由此推出 `fejer_nonneg`：這個和永遠 **≥ 0**。

另外還證明了 `∫₀^{2π} Dₙ = π`（`integral_dirichlet`）。Fejér 核非負這件事，是「Fourier 級數的平均（Cesàro 和）會收斂回原函數」這個 Fejér 定理的關鍵；本章把這塊基礎打好。目前沒有其他模組匯入本章。

## 數學背景

### Fourier 級數與部分和

一個週期為 2π 的函數 `f` 可以展開成 `a₀/2 + ∑ (aₖ cos kx + bₖ sin kx)`。取前 n 項的部分和 `Sₙ f`，可以證明它等於 `f` 和 Dirichlet 核做「卷積」（convolution，一種加權平均）。所以 Dirichlet 核的性質決定了 Fourier 級數收不收斂。

麻煩的是 Dirichlet 核會取負值，導致部分和不一定收斂。Fejér 的想法是改取部分和的**平均** `(S₀ + S₁ + ⋯ + S_{N−1})/N`，對應的核是 `(D₀ + ⋯ + D_{N−1})/N`，叫 Fejér 核。它**永遠非負**，於是平均會乖乖收斂。本章證明的正是「非負」這個關鍵性質（本章沒有除以 N，但除以正數不影響正負號）。

### 積化和差與伸縮

閉式的證明靠高中學過的**積化和差**公式：

```
sin(a + b) − sin(a − b) = 2 cos a · sin b
cos(a − b) − cos(a + b) = 2 sin a · sin b
```

以 Dirichlet 核為例，取 `a = kx`、`b = x/2`：

```
2 cos kx · sin(x/2) = sin((k + ½)x) − sin((k − ½)x)
```

把 `k = 1, …, n` 全部加起來，中間項互相抵消（伸縮），只剩 `sin((n + ½)x) − sin(x/2)`；再加上 `½` 那一項貢獻的 `2·½·sin(x/2) = sin(x/2)`，就得到

```
2 sin(x/2)·Dₙ(x) = sin((n + ½)x)
```

Fejér 核同理：`2 sin(x/2)·sin((n + ½)x) = cos(nx) − cos((n+1)x)`，再伸縮一次，得到 `(2 sin(x/2))²·∑_{n<N} Dₙ = cos 0 − cos Nx = 1 − cos Nx`。

小例子：`N = 1` 時，左邊是 `4 sin²(x/2)·½ = 2 sin²(x/2)`，右邊 `1 − cos x`，正是半角公式。

### 為什麼非負

左邊的 `(2 sin(x/2))²` 是平方，只要 `sin(x/2) ≠ 0` 就嚴格大於 0；右邊 `1 − cos Nx ≥ 0`。所以 `∑ Dₙ(x) = (1 − cos Nx)/(2 sin(x/2))² ≥ 0`。

## 定義與符號

```lean
/-- `½`。 -/
noncomputable def hf : Real := inv (1 + 1)
```

`hf` 就是 ½（「half」），定義為 2 的倒數。配套的 `hf_add : hf + hf = 1` 是之後常用的事實。

```lean
/-- Dirichlet 核 `½ + Σ_{k=1}^{n} cos kx`。 -/
noncomputable def dirichlet (n : Nat) (x : Real) : Real := hf + partialSum (fun k => cos (natCast (k + 1) * x)) n
```

- `n`：要加到第幾項。
- `x`：自變數。
- `partialSum u n` 是 `u 0 + u 1 + ⋯ + u (n−1)`（第 18 章 `Series`），這裡 `u k = cos((k+1)x)`，所以加起來就是 `cos x + cos 2x + ⋯ + cos nx`。
- `natCast` 把自然數轉成實數。

本章沒有為 Fejér 核另外取名字，而是直接寫 `partialSum (fun n => dirichlet n x) N`，即 `D₀(x) + ⋯ + D_{N−1}(x)`。

## 招牌定理精講

### 定理：`Minilib.FTC.dirichlet_closed`

- **Lean 敘述**：

  ```lean
  /-- **Dirichlet 核的閉式**。 -/
  theorem dirichlet_closed (x : Real) : ∀ n, (1 + 1) * sin (hf * x) * dirichlet n x = sin ((natCast n + hf) * x)
  ```

- **白話翻譯**：對任意實數 `x` 與自然數 `n`，`2·sin(x/2)·Dₙ(x) = sin((n + ½)x)`。
- **證明思路**：對 `n` 歸納。
  - `n = 0`：`D₀ = ½`，左邊 `2 sin(x/2)·½ = sin(x/2)`，右邊 `sin((0 + ½)x)`，相等。
  - `n → n+1`：`Dₙ₊₁ = Dₙ + cos((n+1)x)`。由歸納假設與積化和差 `2 cos((n+1)x) sin(x/2) = sin((n+1+½)x) − sin((n+½)x)`，相加即得。
- **Lean 證明逐段解說**：

  基底情形：

  ```lean
    | 0 => by
      show (1 + 1) * sin (hf * x) * (hf + 0) = sin ((natCast 0 + hf) * x)
      rw [show (natCast 0 : Real) = 0 from rfl]; have := hf_add; grind
  ```

  `show` 把 `dirichlet 0 x` 展開成 `hf + 0`（`partialSum _ 0` 依定義是 `0`）。`natCast 0 = 0` 依定義成立（`rfl`）。剩下 `2·sin(½x)·½ = sin(½x)` 交給 `grind`，它需要 `hf + hf = 1` 這個事實。

  歸納步驟：

  ```lean
    | n + 1 => by
      have ih := dirichlet_closed x n
      show (1 + 1) * sin (hf * x) * (hf + (partialSum _ n + cos (natCast (n + 1) * x))) = sin ((natCast (n + 1) + hf) * x)
      have e := sin_sub_sin (natCast (n + 1) * x) (hf * x)
      have h2 := hf_add
      rw [show natCast (n + 1) * x + hf * x = (natCast (n + 1) + hf) * x by grind,
        show natCast (n + 1) * x + -(hf * x) = (natCast n + hf) * x by
          rw [show (natCast (n + 1) : Real) = natCast n + 1 from rfl]; grind] at e
      unfold dirichlet at ih
      grind
  ```

  - `ih` 是歸納假設（直接遞迴呼叫 `dirichlet_closed x n`）。
  - `show` 把 `dirichlet (n+1) x` 展開成 `hf + (前 n 項和 + cos((n+1)x))`。
  - `e` 是積化和差：`sin((n+1)x + x/2) − sin((n+1)x − x/2) = 2 cos((n+1)x)·sin(x/2)`。接著用兩個 `rw [show …]` 把角度整理成 `(n+1+½)x` 與 `(n+½)x`；其中 `natCast (n+1) = natCast n + 1` 也是依定義成立（`rfl`）。
  - `unfold dirichlet at ih` 把歸納假設中的 `dirichlet n x` 也展開，讓 `grind` 看得到同樣的 `partialSum` 式子，最後由 `grind` 把 `ih` 與 `e` 線性組合出目標。

### 定理：`Minilib.FTC.fejer_closed`

- **Lean 敘述**：

  ```lean
  /-- **Fejér 核的閉式**：`(2 sin(x/2))²·Σ_{n<N} Dₙ(x) = 1 − cos Nx`。 -/
  theorem fejer_closed (x : Real) : ∀ N, ((1 + 1) * sin (hf * x)) * ((1 + 1) * sin (hf * x)) * partialSum (fun n => dirichlet n x) N
      = 1 - cos (natCast N * x)
  ```

- **白話翻譯**：對任意 `x` 與 `N`，`(2 sin(x/2))²·(D₀(x) + ⋯ + D_{N−1}(x)) = 1 − cos(Nx)`。
- **證明思路**：對 `N` 歸納。`N = 0` 時兩邊都是 0（空和、`cos 0 = 1`）。歸納步驟多加一項 `D_N`：
  `(2s)²·D_N = 2s·(2s·D_N) = 2s·sin((N+½)x)`（用 `dirichlet_closed`）`= cos(Nx) − cos((N+1)x)`（積化和差）。
  於是 `1 − cos Nx + cos Nx − cos((N+1)x) = 1 − cos((N+1)x)`。
- **Lean 證明逐段解說**：

  ```lean
    | 0 => by show _ * (0 : Real) = 1 - cos (natCast 0 * x); rw [show (natCast 0 : Real) = 0 from rfl, zero_mul, cos_zero]; grind
  ```

  基底：空和為 0，`cos(0·x) = cos 0 = 1`，兩邊都是 0。

  ```lean
    | N + 1 => by
      have ih := fejer_closed x N
      have hd := dirichlet_closed x N
      have e := cos_sub_cos ((natCast N + hf) * x) (hf * x)
      have h2 := hf_add
      rw [show (natCast N + hf) * x + -(hf * x) = natCast N * x by grind,
        show (natCast N + hf) * x + hf * x = natCast (N + 1) * x by
          rw [show (natCast (N + 1) : Real) = natCast N + 1 from rfl]; grind] at e
      show _ * (partialSum (fun n => dirichlet n x) N + dirichlet N x) = 1 - cos (natCast (N + 1) * x)
      have : (1 + 1) * sin (hf * x) * ((1 + 1) * sin (hf * x)) * dirichlet N x = (1 + 1) * sin (hf * x) * sin ((natCast N + hf) * x) := by
        rw [← hd]; grind
      grind
  ```

  - `ih`：歸納假設；`hd`：`dirichlet_closed` 在 `N` 的情形。
  - `e`：`cos((N+½)x − x/2) − cos((N+½)x + x/2) = 2 sin((N+½)x)·sin(x/2)`，經 `rw` 整理後變成 `cos(Nx) − cos((N+1)x) = …`。
  - 中間的 `have : … := by rw [← hd]; grind` 就是「`(2s)²·D_N = 2s·sin((N+½)x)`」這一步：`← hd` 把右邊的 `sin((N+½)x)` 反向換成 `2s·D_N`，剩下乘法重排交給 `grind`。
  - 最後 `grind` 把 `ih`、`e`、這個等式組合起來。

### 定理：`Minilib.FTC.fejer_nonneg`

- **Lean 敘述**：

  ```lean
  /-- **Fejér 核非負**。 -/
  theorem fejer_nonneg {x : Real} (hx : sin (hf * x) ≠ 0) (N : Nat) : 0 ≤ partialSum (fun n => dirichlet n x) N := by
  ```

- **白話翻譯**：只要 `sin(x/2) ≠ 0`（假設 `hx`；也就是 `x` 不是 2π 的整數倍），對任意 `N`，`D₀(x) + ⋯ + D_{N−1}(x) ≥ 0`。
- **證明思路**：由 `fejer_closed`，`(正數)·和 = 1 − cos Nx ≥ 0`，所以和 ≥ 0。要分別證明：(1) `(2 sin(x/2))² > 0`；(2) `cos Nx ≤ 1`；(3) 用反證法：若和 < 0，左邊會 < 0，矛盾。
- **Lean 證明逐段解說**：

  ```lean
    have h := fejer_closed x N
    have hp : 0 < ((1 + 1) * sin (hf * x)) * ((1 + 1) * sin (hf * x)) := by
      have : (1 + 1) * sin (hf * x) ≠ 0 := fun e => hx (by grind)
      rcases le_total 0 ((1 + 1) * sin (hf * x)) with h' | h'
      · exact mul_pos ⟨h', fun e => this e.symm⟩ ⟨h', fun e => this e.symm⟩
      · exact mul_pos_of_neg ⟨h', this⟩ ⟨h', this⟩
  ```

  非零實數的平方為正：分「`2s ≥ 0`」與「`2s ≤ 0`」兩種情形，前者用「正 × 正 = 正」（`mul_pos`），後者用「負 × 負 = 正」（`mul_pos_of_neg`）。因為本庫的 `<` 是「`≤` 且 `≠`」，`⟨h', …⟩` 就是手工組出嚴格不等式。

  ```lean
    have hc : cos (natCast N * x) ≤ 1 := by
      have := sin_sq_add_cos_sq (natCast N * x); have := sq_nonneg (sin (natCast N * x))
      refine le_of_not_lt fun hlt => ?_
      have := mul_lt_mul_right hlt (lt_trans zero_lt_one hlt); grind
  ```

  `cos t ≤ 1`：反設 `1 < cos t`，兩邊乘上正數 `cos t` 得 `cos t < cos² t`，於是 `cos² t > 1`；但 `sin² t + cos² t = 1` 且 `sin² t ≥ 0`，矛盾。`le_of_not_lt` 的意思是「不是 `b < a`，所以 `a ≤ b`」，把證明轉成反證法。

  ```lean
    refine le_of_not_lt fun hlt => ?_
    have := mul_lt_mul_left hlt hp; grind
  ```

  最後再一次反證：若和 `< 0`，乘上正數 `(2s)²` 後左邊 `< 0`，但它等於 `1 − cos Nx ≥ 0`，矛盾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `hf_add` | `½ + ½ = 1` | `2·2⁻¹ = 1` 再 `grind` |
| `sin_sub_sin` | `sin(a+b) − sin(a−b) = 2 cos a sin b` | 和角公式 `sin_add_cos_add` 加 `cos(−b) = cos b`、`sin(−b) = −sin b` |
| `cos_sub_cos` | `cos(a−b) − cos(a+b) = 2 sin a sin b` | 同上，用 cos 的和角公式 |
| `integral_dirichlet` | `∫₀^{2π} Dₙ(x) dx = π` | 對項數歸納：每個 `∫₀^{2π} cos kx = 0`（`integral_cos_nat`，第 140 章），只剩 `∫ ½ = ½·2π = π` |

注意：原始檔開頭的說明文字還提到「`∫₀^{2π} Σ_{n<N} Dₙ = Nπ`」，但檔案裡並沒有對應名稱的定理，實際只證明了單一 `Dₙ` 的積分 `integral_dirichlet`。

## 本章值得注意的 Lean 寫法

- **在定理敘述裡寫 `∀ n`，再用 `| 0 => … | n + 1 => …` 分情形**：這是「用遞迴寫歸納證明」。在 `n + 1` 的分支呼叫 `dirichlet_closed x n` 就得到歸納假設。
- **`induction m with | zero => … | succ m ih => …`**：`integral_dirichlet` 裡用的是另一種歸納寫法——`induction` tactic。`ih` 是歸納假設。兩種寫法效果相同。
- **`show (natCast 0 : Real) = 0 from rfl`**：`show P from 證明` 和 `show P by tactic` 類似，只是後面直接給證明項。這裡的 `rfl` 表示「依定義就相等」。
- **`(sin_add_cos_add a b).1`**：一個定理的結論若是「A ∧ B」，`.1` 取 A、`.2` 取 B。
- **`le_of_not_lt fun hlt => ?_`**：反證法的寫法。先假設 `hlt : b < a`，在 `?_` 處推出矛盾，就得到 `a ≤ b`。
- **`rw [← hd]`**：`←` 表示把等式由右往左使用。

## 小結

本章用積化和差加伸縮的技巧，得到 Dirichlet 核的閉式 `2 sin(x/2)·Dₙ = sin((n+½)x)` 與 Fejér 核的閉式 `(2 sin(x/2))²·∑ Dₙ = 1 − cos Nx`，從而證明 Fejér 核非負，並計算了 `∫₀^{2π} Dₙ = π`。目前沒有其他模組 `import Minilib.FejerKernel`；它和第 140 章（`FourierOrtho`）、第 141 章（`FourierBessel`）、第 142 章（`RiemannLebesgue`）一起構成本庫 Fourier 分析的入門工具。
