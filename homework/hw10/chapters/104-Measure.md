# 第 104 章　Measure：有限測度的可加性與單調性

> [原始檔 Minilib/Measure.lean](../../lean-minilib/Minilib/Measure.lean)（118 行）
>
> 直接匯入 [SigmaAlgebra](./027-SigmaAlgebra.md)、[Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

若可測集合 s 包含在可測集合 t 內，則 s 的測度不大於 t 的測度。

## Lean 定理

[`mono` 的原始宣告](../../lean-minilib/Minilib/Measure.lean#L101)

```lean
theorem mono {s t : Set α} (hs : M.meas s) (ht : M.meas t) (h : s ⊆ t) : m.μ s ≤ m.μ t := by
  have := m.measure_diff hs ht h; have := m.nonneg _ (M.diff_meas ht hs); grind
```

## 怎麼證明

把 t 拆成 s 和 `t \ s`。它們不交，故可把測度相加，而差集的測度非負。有限可加性本身由可數可加性套在後面皆為空集的數列而來。

## 這段 Lean 語法怎麼讀

`:= by` 讓 Lean 進入證明模式。策略指令以目前的假設和要證的結論為輸入，逐步把結論化為更小的目標。

## 同檔可接著讀的宣告

- [`Pairwise`](../../lean-minilib/Minilib/Measure.lean#L27)　集合列兩兩不交。
- [`FiniteMeasure`](../../lean-minilib/Minilib/Measure.lean#L30)　**有限測度**（實數值）。
- [`add_disjoint`](../../lean-minilib/Minilib/Measure.lean#L56)　**有限可加**：`A ∩ B = ∅` ⇒ `μ(A ∪ B) = μA + μB`。
- [`measure_diff`](../../lean-minilib/Minilib/Measure.lean#L95)　**`A ⊆ B` ⇒ `μ(B \\ A) = μB − μA`**。
- [`union_le`](../../lean-minilib/Minilib/Measure.lean#L107)　**次可加** `μ(A ∪ B) ≤ μA + μB`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
