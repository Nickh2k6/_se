# 第 139 章　SinPowIntegral：正弦冪次積分的遞迴

> [原始檔 Minilib/SinPowIntegral.lean](../../lean-minilib/Minilib/SinPowIntegral.lean)（80 行）
>
> 直接匯入 [SinSqIntegral](./137-SinSqIntegral.md)。
>
> 本檔未新增公理。

## 本章重點

若 `Iₙ = ∫₀^π sinⁿ x dx`，則 `(n+2)Iₙ₊₂ = (n+1)Iₙ`。

## Lean 定理

[`sin_pow_reduction` 的原始宣告](../../lean-minilib/Minilib/SinPowIntegral.lean#L31)

```lean
theorem sin_pow_reduction (n : Nat) :
    (natCast n + 1 + 1) * integral (fun x => npow (sin x) (n + 2)) 0 pi
      = (natCast n + 1) * integral (fun x => npow (sin x) n) 0 pi
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

對 `sinⁿ⁺¹·sin` 分部積分。邊界的 sin 為零，留下 `sinⁿ·cos²` 的積分。用 `cos² = 1 − sin²` 分成 `Iₙ` 與 `Iₙ₊₂`，把後者移到左側。

[證明開頭節錄](../../lean-minilib/Minilib/SinPowIntegral.lean#L33)

```lean
:= by
  have hp := le_of_lt pi_pos
  have hbp := integral_by_parts (u := fun x => npow (sin x) (n + 1)) (v := fun x => -cos x)
    (u' := fun x => natCast (n + 1) * npow (sin x) (n + 1 - 1) * cos x) (v' := sin) hp
    (deriv_sin_pow (n + 1)) (fun t => deriv_eq_of (deriv_neg (deriv_cos t)) (by grind))
    (fun t _ _ => continuousAt_of_deriv (deriv_eq_of
      (deriv_mul (deriv_const_mul (natCast (n + 1)) (deriv_sin_pow n t)) (deriv_cos t)) rfl))
```

## 這段 Lean 語法怎麼讀

`funext` 把函式相等化成每個輸入點上的值相等。對 `Set α := α → Prop` 這種謂詞式集合，也可在固定 x 後比較 x 的成員條件。

## 同檔可接著讀的宣告

- [`deriv_sin_pow`](../../lean-minilib/Minilib/SinPowIntegral.lean#L23)　`(sinᵏ)' = k·sinᵏ⁻¹·cos`。
- [`sin_pow_two_three`](../../lean-minilib/Minilib/SinPowIntegral.lean#L68)　`2·I₂ = π`、`3·I₃ = 4`（`I₁ = 2`）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
