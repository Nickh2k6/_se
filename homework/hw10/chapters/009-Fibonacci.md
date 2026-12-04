# 第 9 章　Fibonacci：費氏數列與相鄰項互質

> [原始檔 Minilib/Fibonacci.lean](../../lean-minilib/Minilib/Fibonacci.lean)（58 行）
>
> 直接匯入 [NumberTheory](./007-NumberTheory.md)。
>
> 本檔未新增公理。

## 本章重點

相鄰的費氏數最大公因數為 1。費氏數列從 0、1 開始，每項是前兩項的和。

## Lean 定理

[`fib_coprime` 的原始宣告](../../lean-minilib/Minilib/Fibonacci.lean#L38)

```lean
theorem fib_coprime (n : Nat) : Nat.gcd (fib n) (fib (n + 1)) = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [fib_add_two, Nat.gcd_add_self_right, Nat.gcd_comm]; exact ih
```

## 怎麼證明

用遞迴式把相鄰的一對改成 `Fₙ₊₁` 和 `Fₙ + Fₙ₊₁`。最大公因數在一項加上另一項後保持不變，所以每一步都能退回前一對，最後到 0 和 1。檔案也證明 Cassini 恆等式和加法公式。

## 這段 Lean 語法怎麼讀

`induction n with` 把證明分成 `zero` 與 `succ`。`decide` 直接算出基底情況。`ih` 是前一對費氏數互質的證明，`rw` 把後一對改寫到與它相同，`exact ih` 就能收尾。

## 同檔可接著讀的宣告

- [`fib`](../../lean-minilib/Minilib/Fibonacci.lean#L21)　Fibonacci 數。
- [`cassini`](../../lean-minilib/Minilib/Fibonacci.lean#L29)　**Cassini 恆等式** `F(n)F(n+2) − F(n+1)² = (−1)ⁿ⁺¹`。
- [`fib_add`](../../lean-minilib/Minilib/Fibonacci.lean#L44)　**加法公式** `F(m + n + 1) = F(m + 1)F(n + 1) + F(m)F(n)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
