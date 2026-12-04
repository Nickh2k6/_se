# 第 195 章　EBounds：估計 e 與階乘的下界

> [原始檔 Minilib/EBounds.lean](../../lean-minilib/Minilib/EBounds.lean)（58 行）
>
> 直接匯入 [EIrrational](./101-EIrrational.md)、[ExpGrowth](./070-ExpGrowth.md)。
>
> 本檔未新增公理。

## 本章重點

e 至少為 8/3，至多為 17/6。

## Lean 定理

[`e_bounds` 的原始宣告](../../lean-minilib/Minilib/EBounds.lean#L23)

```lean
theorem e_bounds : 8 ≤ 3 * e ∧ 6 * e ≤ 17
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

先把指數級數在 1 處加到第三次項，用所有剩餘項為正得到下界。另一方面，用階乘尾項的幾何界估計從低階截斷點之後的總和，得到上界。類似的單項低於總和也給階乘下界。

[證明開頭節錄](../../lean-minilib/Minilib/EBounds.lean#L23)

```lean
:= by
  obtain ⟨lo, hi⟩ := tail_bounds 2
  have i2 : (2 : Real) * inv 2 = 1 := mul_inv_cancel _ (fun e => (natCast_pos 2 (by decide)).2 e.symm)
  have i3 : (3 : Real) * inv 3 = 1 := mul_inv_cancel _ (fun e => (natCast_pos 3 (by decide)).2 e.symm)
  have c1 : natCast 1 + 1 = (2 : Real) := by show natCast 0 + 1 + 1 = natCast 2; rfl
  have c2 : natCast 2 + 1 = (3 : Real) := rfl
  have t1 : expTerm 1 1 = 1 := by
```

## 這段 Lean 語法怎麼讀

`constructor` 把可由兩個部件組成的命題拆開。若目標是 `A ↔ B`，兩個目標是正反方向。若目標是 `A ∧ B`，則分別證明 A 與 B。

## 同檔可接著讀的宣告

- [`npow_le_fact_mul_exp`](../../lean-minilib/Minilib/EBounds.lean#L45)　**`nⁿ ≤ n!·eⁿ`**，即 `n! ≥ (n/e)ⁿ`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
