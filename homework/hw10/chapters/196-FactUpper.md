# 第 196 章　FactUpper：階乘的指數上界

> [原始檔 Minilib/FactUpper.lean](../../lean-minilib/Minilib/FactUpper.lean)（82 行）
>
> 直接匯入 [EulerGamma](./186-EulerGamma.md)、[EBounds](./195-EBounds.md)、[ExpPowBound](./071-ExpPowBound.md)。
>
> 本檔未新增公理。

## 本章重點

階乘滿足 `e^n·n! ≤ (n+1)^(n+1)`。

## Lean 定理

[`exp_mul_fact_le` 的原始宣告](../../lean-minilib/Minilib/FactUpper.lean#L58)

```lean
theorem exp_mul_fact_le (n : Nat) :
    exp (natCast n) * natCast (NumberTheory.fact n) ≤ npow (natCast n + 1) (n + 1)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

以歸納處理 n，使用階乘的乘法遞迴把新增因子提出。剩下的比較可化成一個略大於 1 的冪次與 e 的比較，由對數下界推出所需方向。

[證明開頭節錄](../../lean-minilib/Minilib/FactUpper.lean#L59)

```lean
:= by
  induction n with
  | zero =>
    show exp 0 * natCast 1 ≤ One.one * (natCast 0 + 1)
    rw [exp_zero, show natCast 1 = (1 : Real) from zero_add 1, show natCast 0 + 1 = (1 : Real) from zero_add 1]
    show (1 : Real) * 1 ≤ 1 * 1; exact le_refl _
  | succ n ih =>
```

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

## 同檔可接著讀的宣告

- [`e_mul_npow_le`](../../lean-minilib/Minilib/FactUpper.lean#L30)　`m > 0` ⇒ `e ≤ ((m + 1)/m)ᵐ⁺¹`，以 `m^{k}·e ≤ (m + 1)^{k}`（`k = m + 1`）的形式。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
