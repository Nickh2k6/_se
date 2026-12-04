# 第 115 章　OuterMeasure：定義在所有集合上的外測度

> [原始檔 Minilib/OuterMeasure.lean](../../lean-minilib/Minilib/OuterMeasure.lean)（72 行）
>
> 直接匯入 [MeasureExamples](./114-MeasureExamples.md)。
>
> 本檔未新增公理。

## 本章重點

兩集合聯集的外測度不超過各自外測度的和。

## Lean 定理

[`union_le` 的原始宣告](../../lean-minilib/Minilib/OuterMeasure.lean#L38)

```lean
theorem union_le (s t : Set α) : m.μ (s ∪ t) ≤ m.μ s + m.μ t
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把兩個集合排成可數集合列的頭兩項，後面接空集。空集外測度為零，純量級數因此只剩兩項，把它送入可數次可加性即可。

[證明開頭節錄](../../lean-minilib/Minilib/OuterMeasure.lean#L38)

```lean
:= by
  have h := m.iUnion_le (FiniteMeasure.pairSeq s t) (m.μ s + m.μ t) (by
    have h2 := FiniteMeasure.eventually_const_hasSum (u := fun n => m.μ (FiniteMeasure.pairSeq s t n))
      (N := 2) (fun n hn => by
        show m.μ (FiniteMeasure.pairSeq s t n) = 0
        unfold FiniteMeasure.pairSeq; simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ite_false]; exact m.empty)
    have e : partialSum (fun n => m.μ (FiniteMeasure.pairSeq s t n)) 2 = m.μ s + m.μ t := by
```

## 這段 Lean 語法怎麼讀

`show` 把目標寫成展開後較容易對照的式子，Lean 會檢查新舊目標在定義上相同。`fun x => …` 建立一個接收 x 的函式，也能用於給出「對任意 x」的證明。

## 同檔可接著讀的宣告

- [`OuterMeasure`](../../lean-minilib/Minilib/OuterMeasure.lean#L24)　**外測度**。
- [`FiniteMeasure.toOuter`](../../lean-minilib/Minilib/OuterMeasure.lean#L64)　定義在所有集合上的有限測度就是外測度。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
