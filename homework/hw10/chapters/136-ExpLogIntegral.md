# 第 136 章　ExpLogIntegral：指數與對數的定積分

> [原始檔 Minilib/ExpLogIntegral.lean](../../lean-minilib/Minilib/ExpLogIntegral.lean)（43 行）
>
> 直接匯入 [LogIntegral](./135-LogIntegral.md)。
>
> 本檔未新增公理。

## 本章重點

對 x 至少為 1，log 從 1 到 x 的積分等於 `x·log x − x + 1`。

## Lean 定理

[`integral_log` 的原始宣告](../../lean-minilib/Minilib/ExpLogIntegral.lean#L32)

```lean
theorem integral_log {x : Real} (hx : 1 ≤ x) : integral log 1 x = x * log x - x + 1 := by
  have hpos : ∀ t : Real, 1 ≤ t → 0 < t := fun t h => lt_of_lt_of_le zero_lt_one h
  rw [ftc2 (F := fun s => s * log s - s) hx
    (fun t h1 _ => continuousAt_of_deriv (deriv_xlogx (hpos t h1)))
    (fun t h1 _ => deriv_xlogx (hpos t (le_of_lt h1)))
    (fun t h1 _ => log_continuousAt (hpos t h1))]
  show x * log x - x - (1 * log 1 - 1) = _
  rw [log_one]; grind
```

## 怎麼證明

先用乘法求導證明 `t·log t − t` 的導數是 log t，因為 `t·(1/t)` 與減去 t 的導數抵消。接著套微積分基本定理，代入 x 和 1。

## 這段 Lean 語法怎麼讀

`show` 把目標寫成展開後較容易對照的式子，Lean 會檢查新舊目標在定義上相同。`fun x => …` 建立一個接收 x 的函式，也能用於給出「對任意 x」的證明。

## 同檔可接著讀的宣告

- [`integral_exp`](../../lean-minilib/Minilib/ExpLogIntegral.lean#L23)　**`∫ₐᵇ eˣ dx = eᵇ − eᵃ`**。
- [`deriv_xlogx`](../../lean-minilib/Minilib/ExpLogIntegral.lean#L27)　`(t log t − t)' = log t`（`t > 0`）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
