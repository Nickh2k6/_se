# 第 124 章　BernoulliProc：從獨立試驗到二項分布

> [原始檔 Minilib/BernoulliProc.lean](../../lean-minilib/Minilib/BernoulliProc.lean)（144 行）
>
> 直接匯入 [MeasureExamples](./114-MeasureExamples.md)、[Binomial](./006-Binomial.md)。
>
> 本檔未新增公理。

## 本章重點

前 n 次 Bernoulli 試驗中成功 k 次的機率，由二項式係數乘成功與失敗機率的相應冪次給出。Bernoulli 試驗每次只有成功和失敗。

## Lean 定理

[`prob_Sev` 的原始宣告](../../lean-minilib/Minilib/BernoulliProc.lean#L111)

```lean
theorem prob_Sev : ∀ n k, m.μ (B.Sev n k)
    = natCast (Binomial.choose n k) * npow B.p k * npow (1 - B.p) (n - k)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

第 n+1 步的恰好 k 次成功事件，可按最後一次成敗切成互斥的兩部分。獨立性使機率分別乘上 p 或 1−p，歸納假設和 Pascal 遞迴把兩項合為新的二項機率。

若要對照 Lean 的分支，可依 n 與 k 讀成這四類。

1. 沒有做試驗且 k 為零，事件是全集，機率為 1。
2. 沒有做試驗但 k 為正，事件是空集。
3. 做了新的一次試驗且 k 為零，只能從舊的零成功事件接一次失敗。
4. 做了新的一次試驗且 k 為正，舊成功數可以是 k 或 k−1。把兩種來源加起來就對到 Pascal 遞迴。

[證明開頭節錄](../../lean-minilib/Minilib/BernoulliProc.lean#L113)

```lean
  | 0, 0 => by
    rw [Sev_zero_zero, B.isProb]
    show (1 : Real) = natCast 1 * One.one * One.one
    rw [show natCast 1 = (1 : Real) from zero_add 1, show (One.one : Real) = 1 from rfl, one_mul, one_mul]
  | 0, k + 1 => by
    rw [Sev_zero_succ, m.empty, show Binomial.choose 0 (k + 1) = 0 from rfl]
    show (0 : Real) = 0 * _ * _; rw [zero_mul, zero_mul]
```

## 這段 Lean 語法怎麼讀

每個 `| … => …` 是一個依參數形狀選擇的證明分支。像 `n + 1` 的分支會給一個前驅索引 n，於是能把遞迴公式與較早情況的證明合在一起。

## 同檔可接著讀的宣告

- [`Determined`](../../lean-minilib/Minilib/BernoulliProc.lean#L28)　`E` 只由 `A₀, …, Aₙ₋₁` 決定。
- [`BernoulliProc`](../../lean-minilib/Minilib/BernoulliProc.lean#L32)　**Bernoulli 過程**。
- [`indep_diff`](../../lean-minilib/Minilib/BernoulliProc.lean#L101)　與 `Aₙ` 的補集也獨立：`P(E \\ Aₙ) = P(E)(1 − p)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
