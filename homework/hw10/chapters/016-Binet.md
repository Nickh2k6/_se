# 第 16 章　Binet：費氏數列的閉合公式

> [原始檔 Minilib/Binet.lean](../../lean-minilib/Minilib/Binet.lean)（66 行）
>
> 直接匯入 [Fibonacci](./009-Fibonacci.md)、[Sqrt](./015-Sqrt.md)。
>
> 本檔未新增公理。

## 本章重點

記 φ、ψ 為 (1±√5)/2，則 `√5·Fₙ = φⁿ − ψⁿ`。閉合公式是直接用索引 n 算出結果的式子。

## Lean 定理

[`binet` 的原始宣告](../../lean-minilib/Minilib/Binet.lean#L48)

```lean
theorem binet : ∀ n : Nat, sqrt5 * natCast (fib n) = npow phi n - npow psi n
  | 0 => by show sqrt5 * 0 = One.one - One.one; rw [mul_zero]; grind
  | 1 => by
    show sqrt5 * natCast 1 = One.one * phi - One.one * psi
    rw [show natCast 1 = (1 : Real) from zero_add 1, show (One.one : Real) = 1 from rfl, mul_one, one_mul, one_mul,
      phi_sub_psi]
  | n + 2 => by
    have h0 := binet n; have h1 := binet (n + 1)
    obtain ⟨hp, hq⟩ := phi_sq
    rw [natCast_fib_add_two]
    have e1 : npow phi (n + 2) = npow phi n * (phi * phi) := by show npow phi n * phi * phi = _; grind
    have e2 : npow psi (n + 2) = npow psi n * (psi * psi) := by show npow psi n * psi * psi = _; grind
    have e3 : npow phi (n + 1) = npow phi n * phi := rfl
    have e4 : npow psi (n + 1) = npow psi n * psi := rfl
    rw [e1, e2, hp, hq]; rw [e3, e4] at h1; grind
```

## 怎麼證明

由平方根性質得到 φ²=φ+1 與 ψ²=ψ+1，所以兩者的冪差跟費氏數同樣遵守二階遞迴。檢查第 0、1 項，再把兩個已知等式加起來推進一項。

## 這段 Lean 語法怎麼讀

`| n + 2 =>` 依參數的形狀選擇證明分支，這裡可以呼叫 `binet n` 和 `binet (n + 1)` 取得兩個較小索引的結果。程式的 `natCast` 將自然數費氏值轉成實數後才進行乘減。

## 同檔可接著讀的宣告

- [`sqrt5`](../../lean-minilib/Minilib/Binet.lean#L23)　`√5`。
- [`phi`](../../lean-minilib/Minilib/Binet.lean#L28)　黃金比 `φ = (1 + √5)/2`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
