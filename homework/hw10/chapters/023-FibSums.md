# 第 23 章　FibSums：費氏數的總和與平方和

> [原始檔 Minilib/FibSums.lean](../../lean-minilib/Minilib/FibSums.lean)（42 行）
>
> 直接匯入 [Fibonacci](./009-Fibonacci.md)、[ChooseIdent](./022-ChooseIdent.md)。
>
> 本檔未新增公理。

## 本章重點

費氏數從第 0 項到第 n 項的平方和等於 `Fₙ·Fₙ₊₁`。

## Lean 定理

[`sum_fib_sq` 的原始宣告](../../lean-minilib/Minilib/FibSums.lean#L30)

```lean
theorem sum_fib_sq : ∀ n, sumN (fun k => fib k * fib k) (n + 1) = fib n * fib (n + 1)
  | 0 => rfl
  | n + 1 => by
    show sumN (fun k => fib k * fib k) (n + 1) + fib (n + 1) * fib (n + 1) = fib (n + 1) * fib (n + 2)
    rw [sum_fib_sq n, fib_add_two]; grind
```

## 怎麼證明

歸納時把新增的 `Fₙ₊₁²` 和舊結果 `Fₙ·Fₙ₊₁` 相加，提出共同因子 `Fₙ₊₁`，另一個因子剛好是 `Fₙ₊₂`。普通總和和奇數項總和也利用相同的遞迴。

## 這段 Lean 語法怎麼讀

每個 `| … => …` 是一個依參數形狀選擇的證明分支。像 `n + 1` 的分支會給一個前驅索引 n，於是能把遞迴公式與較早情況的證明合在一起。

## 同檔可接著讀的宣告

- [`sum_fib`](../../lean-minilib/Minilib/FibSums.lean#L23)　**`Σ_{k<n} Fₖ + 1 = Fₙ₊₁`**。
- [`fib_odd`](../../lean-minilib/Minilib/FibSums.lean#L37)　**`F₂ₙ₊₁ = Fₙ² + Fₙ₊₁²`**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
