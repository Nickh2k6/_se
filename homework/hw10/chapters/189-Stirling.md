# 第 189 章　Stirling：由 Wallis 乘積找出 Stirling 常數

> [原始檔 Minilib/Stirling.lean](../../lean-minilib/Minilib/Stirling.lean)（144 行）
>
> 直接匯入 [StirlingSeq](./188-StirlingSeq.md)、[Wallis](./147-Wallis.md)。
>
> 本檔未新增公理。

## 本章重點

令 `m=n+1`，`exp (stirD n)` 是階乘平方正規化後的比值 `(m!)²e^(2m)/m^(2m+1)`。定理證明這個比值趨近 `2π`。

## Lean 定理

[`stirling_exp` 的原始宣告](../../lean-minilib/Minilib/Stirling.lean#L138)

```lean
theorem stirling_exp : SeqTendsTo (fun n => exp (stirD n)) (pi + pi) := by
  have := continuousAt_seq (continuousAt_of_deriv (deriv_exp (log (pi + pi)))) stirling
  rwa [exp_log (by have := pi_pos; grind)] at this
```

## 怎麼證明

前一章確立對數修正量有極限。將 Wallis 乘積取對數，寫成兩個不同索引的修正量之差及顯式常數，再利用 Wallis 極限定出修正量的極限。最後以 exp 的連續性回到正規化比值。

## 這段 Lean 語法怎麼讀

`:= by` 讓 Lean 進入證明模式。策略指令以目前的假設和要證的結論為輸入，逐步把結論化為更小的目標。

## 同檔可接著讀的宣告

- [`Dm`](../../lean-minilib/Minilib/Stirling.lean#L25)　`Dm m = 2 log(m!) − (2m + 1) log m + 2m`。
- [`log_wallis`](../../lean-minilib/Minilib/Stirling.lean#L71)　**`log(2Wₖ) = 2 Dm k − Dm (2k) + log k − log(2k + 1)`**（`k ≥ 1`）。
- [`stirling`](../../lean-minilib/Minilib/Stirling.lean#L103)　**Stirling 公式**：`Dₙ → log(2π)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
