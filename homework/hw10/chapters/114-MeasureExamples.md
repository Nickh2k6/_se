# 第 114 章　MeasureExamples：單點測度與測度的組合

> [原始檔 Minilib/MeasureExamples.lean](../../lean-minilib/Minilib/MeasureExamples.lean)（100 行）
>
> 直接匯入 [BorelCantelli](./113-BorelCantelli.md)。
>
> 本檔未新增公理。

## 本章重點

把全部質量放在單一點得到的 Dirac 測度，在整個空間上的值為 1。

## Lean 定理

[`dirac_isProb` 的原始宣告](../../lean-minilib/Minilib/MeasureExamples.lean#L96)

```lean
theorem dirac_isProb (x : α) : (dirac x).IsProb := ite_eq_left (mem_univ x)
```

## 怎麼證明

檢查可數可加時，兩兩不交的集合列中最多一個含該點。若有這一項，指示數列的和為 1，否則為 0。全集一定含該點，所以可再證明總質量為 1。

## 這段 Lean 語法怎麼讀

`:=` 後直接放證明項時，可以把已證的定理當作函式來用，依次給它所需的參數和假設。Lean 會檢查所得證明的型別等於冒號後的命題。

## 同檔可接著讀的宣告

- [`dirac`](../../lean-minilib/Minilib/MeasureExamples.lean#L39)　**Dirac 測度** `δₓ`。
- [`add`](../../lean-minilib/Minilib/MeasureExamples.lean#L66)　兩個測度的和。
- [`partialSum_indicator`](../../lean-minilib/Minilib/MeasureExamples.lean#L26)　指標序列的部分和：`Σ_{i<n} [i = k] = [k < n]`。
- [`prob_compl`](../../lean-minilib/Minilib/MeasureExamples.lean#L91)　`P(Aᶜ) = 1 − P(A)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
