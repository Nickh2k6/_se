# 第 135 章　LogIntegral：倒數積分得到自然對數

> [原始檔 Minilib/LogIntegral.lean](../../lean-minilib/Minilib/LogIntegral.lean)（32 行）
>
> 直接匯入 [FTC](./072-FTC.md)、[Log](./061-Log.md)。
>
> 本檔未新增公理。

## 本章重點

當 x 至少為 1，從 1 到 x 積分倒數函式得到 log x。

## Lean 定理

[`integral_inv_eq_log` 的原始宣告](../../lean-minilib/Minilib/LogIntegral.lean#L25)

```lean
theorem integral_inv_eq_log {x : Real} (hx : 1 ≤ x) : integral (fun t => inv t) 1 x = log x := by
  rw [ftc2 hx (fun t h1 _ => log_continuousAt (lt_of_lt_of_le zero_lt_one h1))
    (fun t h1 _ => deriv_log (lt_trans zero_lt_one h1)) (continuousOn_inv zero_lt_one), log_one]
  grind
```

## 怎麼證明

正區間上的倒數函式連續，且 log 的導數是倒數。將兩個事實作為基本定理的假設，得到 log 的端點差，再用 `log 1=0`。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
