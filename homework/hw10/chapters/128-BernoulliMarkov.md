# 第 128 章　BernoulliMarkov：由四階動差估計偏差事件

> [原始檔 Minilib/BernoulliMarkov.lean](../../lean-minilib/Minilib/BernoulliMarkov.lean)（133 行）
>
> 直接匯入 [BernoulliMoments](./125-BernoulliMoments.md)。
>
> 本檔未新增公理。

## 本章重點

成功次數偏離平均至少 t 的事件，其機率乘 t⁴ 不超過第四階中心動差，因此這個乘積至多為 `3n²`。定理要求 `t ≥ 0`。

## Lean 定理

[`markov4` 的原始宣告](../../lean-minilib/Minilib/BernoulliMarkov.lean#L111)

```lean
theorem markov4 (n : Nat) {t : Real} (ht : 0 ≤ t) :
    t * t * t * t * m.μ (B.Ev n fun k => t ≤ LinearOrderedField.abs (B.dev n k)) ≤ 3 * (natCast n * natCast n)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把事件機率寫成二項分布下的指示函式期望。在事件內，t⁴ 至多為偏差四次方，事件外指示項是零。用期望的單調性累加，再套已證的四階動差上界。

[證明開頭節錄](../../lean-minilib/Minilib/BernoulliMarkov.lean#L112)

```lean
:= by
  rw [B.prob_Ev, ← B.E_smul]
  refine le_trans _ _ _ (B.E_mono n fun k => ?_) (B.E_dev4_le n)
  by_cases hk : t ≤ LinearOrderedField.abs (B.dev n k)
  · rw [ite_eq_left hk, mul_one]
    have h0 := abs_nonneg (B.dev n k)
    have hsq : B.dev n k * B.dev n k = LinearOrderedField.abs (B.dev n k) * LinearOrderedField.abs (B.dev n k) := by
```

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`Ev`](../../lean-minilib/Minilib/BernoulliMarkov.lean#L36)　由成功數決定的事件 `{c(Sₙ)}`。
- [`EvBelow`](../../lean-minilib/Minilib/BernoulliMarkov.lean#L39)　只看 `Sₙ < K` 的部分。
- [`prob_Ev`](../../lean-minilib/Minilib/BernoulliMarkov.lean#L94)　**`P(c(Sₙ)) = Σ_{k≤n} [c k] P(Sₙ = k)`**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
