# 第 75 章　QMAM：平方平均與算術平均

> [原始檔 Minilib/QMAM.lean](../../lean-minilib/Minilib/QMAM.lean)（45 行）
>
> 直接匯入 [Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

有限實數的總和平方不超過項數乘平方和。

## Lean 定理

[`sq_sum_le` 的原始宣告](../../lean-minilib/Minilib/QMAM.lean#L32)

```lean
theorem sq_sum_le (a : Nat → Real) (n : Nat) :
    partialSum a n * partialSum a n ≤ natCast n * partialSum (fun k => a k * a k) n := by
  induction n with
  | zero => show (0 : Real) * 0 ≤ 0 * 0; exact le_refl _
  | succ n ih =>
    show (partialSum a n + a n) * (partialSum a n + a n)
      ≤ (natCast n + 1) * (partialSum (fun k => a k * a k) n + a n * a n)
    have h := partialSum_nonneg (fun k => sq_nonneg (a k - a n)) n
    rw [partialSum_sq_dev] at h
    grind
```

## 怎麼證明

以算術平均為中心，將各項偏差平方加總。這個和非負，展開後的一次項與常數項可合併成總和平方的倍數。正項數時清掉分母，零項數另外直接計算。

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
