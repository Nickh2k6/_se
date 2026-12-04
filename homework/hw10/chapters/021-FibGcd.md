# 第 21 章　FibGcd：費氏數的最大公因數

> [原始檔 Minilib/FibGcd.lean](../../lean-minilib/Minilib/FibGcd.lean)（45 行）
>
> 直接匯入 [Fibonacci](./009-Fibonacci.md)。
>
> 本檔未新增公理。

## 本章重點

先取兩個索引的最大公因數再算費氏數，與直接取兩個費氏數的最大公因數相同。

## Lean 定理

[`fib_gcd` 的原始宣告](../../lean-minilib/Minilib/FibGcd.lean#L38)

```lean
theorem fib_gcd (m n : Nat) : Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp [fib]
  | H1 m n _ ih => rw [Nat.gcd_comm, gcd_fib_mod, ih, ← Nat.gcd_rec]
```

## 怎麼證明

利用費氏數加法公式和相鄰項互質，證明大索引扣掉小索引時，兩個費氏數的最大公因數不變。將這一步推廣到取餘數，便能在索引上做 Euclid 輾轉相除。

## 這段 Lean 語法怎麼讀

`induction m, n using Nat.gcd.induction` 指定跟最大公因數演算法一致的歸納法。因此 `ih` 的索引已換成餘數與除數，可以直接在 `gcd_fib_mod` 改寫後套用。

## 同檔可接著讀的宣告

- [`gcd_fib_add`](../../lean-minilib/Minilib/FibGcd.lean#L21)　`gcd(Fₖ₊ₙ, Fₙ) = gcd(Fₖ, Fₙ)`。
- [`gcd_fib_mod`](../../lean-minilib/Minilib/FibGcd.lean#L28)　`gcd(Fₙ, Fₘ) = gcd(F_{n mod m}, Fₘ)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
