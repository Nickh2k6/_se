# 第 161 章　Stats：有限資料的平均數與變異數

> [原始檔 Minilib/Stats.lean](../../lean-minilib/Minilib/Stats.lean)（267 行）
>
> 直接匯入 [Real](./012-Real.md)。
>
> 本檔未新增公理。

## 本章重點

對非空的資料串列，變異數等於平方的平均減平均數的平方。

## Lean 定理

[`variance_eq` 的原始宣告](../../lean-minilib/Minilib/Stats.lean#L225)

```lean
theorem variance_eq (xs : List Real) (hne : xs ≠ []) :
    variance xs
      = mean (xs.map fun x => Ring.sq x) - Ring.sq (mean xs)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把每筆資料的偏差平方展開，再用總和和平均的線性，以及常數串列的平均計算。代回原平均數後，中間的兩倍項與常數平方項合併成減去一次平均平方。

[證明開頭節錄](../../lean-minilib/Minilib/Stats.lean#L227)

```lean
:= by
  show mean (xs.map fun x => Ring.sq (x - mean xs))
      = mean (xs.map fun x => Ring.sq x) - Ring.sq (mean xs)
  have e1 : mean (xs.map fun x => Ring.sq (x - mean xs))
      = mean (xs.map fun x =>
          Ring.sq x + (-(mean xs * x)) + (-(x * mean xs) + Ring.sq (mean xs))) :=
    mean_congr hne fun x _ => Ring.sq_sub x (mean xs)
```

## 這段 Lean 語法怎麼讀

`xs.map fun x => Ring.sq x` 和 Python 的 `[x*x for x in xs]` 一樣逐項產生新串列。`hne : xs ≠ []` 用在平均值的定理，確保串列長度不為零。

## 同檔可接著讀的宣告

- [`listSum`](../../lean-minilib/Minilib/Stats.lean#L29)　列表的總和。
- [`mean`](../../lean-minilib/Minilib/Stats.lean#L133)　平均數（總和除以長度；空列表定為 0）。
- [`mean_congr`](../../lean-minilib/Minilib/Stats.lean#L196)　逐點相等的函數，平均數相等。
- [`mean_add_map`](../../lean-minilib/Minilib/Stats.lean#L203)　平均數對逐點加法分配（非空）。
- [`mean_neg_map`](../../lean-minilib/Minilib/Stats.lean#L213)　逐點取負的平均數為平均數取負。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
