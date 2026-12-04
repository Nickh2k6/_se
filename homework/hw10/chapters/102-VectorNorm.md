# 第 102 章　VectorNorm：有限維歐氏範數的三角不等式

> [原始檔 Minilib/VectorNorm.lean](../../lean-minilib/Minilib/VectorNorm.lean)（69 行）
>
> 直接匯入 [Series](./018-Series.md)、[Sqrt](./015-Sqrt.md)。
>
> 本檔未新增公理。

## 本章重點

兩個有限維向量相加的範數，不超過它們的範數和。

## Lean 定理

[`norm_add_le` 的原始宣告](../../lean-minilib/Minilib/VectorNorm.lean#L47)

```lean
theorem norm_add_le (n : Nat) (a b : Nat → Real) :
    normN n (fun k => a k + b k) ≤ normN n a + normN n b := by
  refine le_of_mul_self_le (add_nonneg (normN_nonneg n a) (normN_nonneg n b)) ?_
  rw [normN_mul_self]
  have e : dotN n (fun k => a k + b k) (fun k => a k + b k) = dotN n a a + (dotN n a b + dotN n a b) + dotN n b b := by
    unfold dotN
    rw [← partialSum_add, ← partialSum_add, ← partialSum_add]
    exact partialSum_congr (fun k => by grind) n
  have h1 := le_abs_self (dotN n a b)
  have h2 := abs_dot_le n a b
  have h3 := normN_mul_self n a
  have h4 := normN_mul_self n b
  rw [e]; grind
```

## 怎麼證明

先平方並展開平方和，得到兩個原範數平方及兩倍內積。有限和的 Cauchy–Schwarz 把內積壓在範數乘積下，右邊便是兩範數和的平方。兩邊非負，於是可比較開方後的量。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`dotN`](../../lean-minilib/Minilib/VectorNorm.lean#L24)　內積 `a·b = Σ_{k<n} aₖ bₖ`。
- [`normN`](../../lean-minilib/Minilib/VectorNorm.lean#L27)　範數 `‖a‖ = √(a·a)`。
- [`abs_dot_le`](../../lean-minilib/Minilib/VectorNorm.lean#L38)　**Cauchy–Schwarz**（範數形式）：`|a·b| ≤ ‖a‖‖b‖`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
