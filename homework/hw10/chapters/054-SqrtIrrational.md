# 第 54 章　SqrtIrrational：非完全平方數的平方根

> [原始檔 Minilib/SqrtIrrational.lean](../../lean-minilib/Minilib/SqrtIrrational.lean)（62 行）
>
> 直接匯入 [Sqrt](./015-Sqrt.md)。
>
> 本檔未新增公理。

## 本章重點

自然數 n 若不是完全平方，其實數平方根不能寫成定理所表達的自然數比值。

## Lean 定理

[`sqrt_irrational` 的原始宣告](../../lean-minilib/Minilib/SqrtIrrational.lean#L47)

```lean
theorem sqrt_irrational {n x y : Nat} (hy : y ≠ 0) (h : natCast x * Field.inv (natCast y) = sqrt (natCast n)) :
    ∃ r, n = r * r := by
  have hypos : (0 : Real) < natCast y := natCast_pos y (Nat.pos_of_ne_zero hy)
  have hw : Field.inv (natCast y) * natCast y = 1 := Field.inv_mul_cancel _ (Ne.symm hypos.right)
  have hsq : natCast x * Field.inv (natCast y) * (natCast x * Field.inv (natCast y)) = natCast n := by
    rw [h]; exact mul_self_sqrt (natCast_nonneg n)
  have hreal : natCast x * natCast x = natCast n * (natCast y * natCast y) := by grind
  have hnat : x * x = n * (y * y) := by
    apply natCast_inj
    rw [natCast_mul, natCast_mul, natCast_mul]
    exact hreal
  exact NumberTheory.sq_of_mul_self_eq hy hnat
```

## 怎麼證明

若平方根可寫成 x/y，平方後得到 `x²=n·y²`。先用最大公因數約分，再藉由互質性從整除推出約分後分母為 1，從而得到 n 必須是完全平方。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`sq_of_mul_self_eq`](../../lean-minilib/Minilib/SqrtIrrational.lean#L20)　**`x² = n·y²`（`y ≠ 0`）⇒ `n` 是完全平方**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
