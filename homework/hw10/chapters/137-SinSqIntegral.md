# 第 137 章　SinSqIntegral：正弦平方的積分

> [原始檔 Minilib/SinSqIntegral.lean](../../lean-minilib/Minilib/SinSqIntegral.lean)（47 行）
>
> 直接匯入 [Substitution](./130-Substitution.md)、[IntegralCS](./058-IntegralCS.md)。
>
> 本檔未新增公理。

## 本章重點

從 0 到 π 積分 sin²，得到 π/2。

## Lean 定理

[`integral_sin_sq` 的原始宣告](../../lean-minilib/Minilib/SinSqIntegral.lean#L37)

```lean
theorem integral_sin_sq : (1 + 1) * integral (fun x => sin x * sin x) 0 pi = pi := by
  have hc := continuousOn_mul (continuousOn_sin 0 pi) (continuousOn_sin 0 pi)
  have h := ftc2 (F := fun t => (t + t) - sin (t + t)) (le_of_lt pi_pos)
    (fun t _ _ => continuousAt_of_deriv (deriv_sin_sq_anti t)) (fun t _ _ => deriv_sin_sq_anti t)
    (continuousOn_const_mul (1 + 1 + 1 + 1) hc)
  rw [integral_const_mul _ (le_of_lt pi_pos) hc] at h
  rw [sin_two_pi, add_zero, sin_zero] at h; grind
```

## 怎麼證明

先由兩角相加公式得倍角公式，改寫 sin² 為 `(1−cos(2x))/2`。寫出相應反導函式，最後在 0、π 評值，正弦項消失。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`sin_double`](../../lean-minilib/Minilib/SinSqIntegral.lean#L22)　**`sin 2x = 2 sin x cos x`**。
- [`cos_double`](../../lean-minilib/Minilib/SinSqIntegral.lean#L26)　**`cos 2x = 1 − 2 sin² x`**。
- [`deriv_sin_sq_anti`](../../lean-minilib/Minilib/SinSqIntegral.lean#L30)　`(2t − sin 2t)' = 4 sin² t`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
