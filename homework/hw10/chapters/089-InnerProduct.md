# 第 89 章　InnerProduct：內積空間的 Cauchy–Schwarz 不等式

> [原始檔 Minilib/InnerProduct.lean](../../lean-minilib/Minilib/InnerProduct.lean)（160 行）
>
> 直接匯入 [NormedSpace](./087-NormedSpace.md)、[DoubleSeries](./088-DoubleSeries.md)。
>
> 本檔未新增公理。

## 本章重點

兩向量內積的平方不超過它們各自內積平方量的乘積，即 `⟨u,v⟩² ≤ ⟨u,u⟩⟨v,v⟩`。

## Lean 定理

[`cauchy_schwarz` 的原始宣告](../../lean-minilib/Minilib/InnerProduct.lean#L57)

```lean
theorem cauchy_schwarz (u v : V) : inner u v * inner u v ≤ inner u u * inner v v
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把某個由 u 和 v 線性組成的向量與自己做內積，這必非負。用雙線性展開並調好係數，可把結果整理成需要的不等式。平方形式避免處理開根號。

[證明開頭節錄](../../lean-minilib/Minilib/InnerProduct.lean#L57)

```lean
:= by
  have Q : ∀ s t : Real, 0 ≤ s * s * inner u u + (s * t + s * t) * inner u v + t * t * inner v v :=
    fun s t => by rw [← inner_expand]; exact inner_self_nonneg _
  have hA := inner_self_nonneg u; have hC := inner_self_nonneg v
  generalize inner u u = A at *
  generalize inner u v = Bv at *
  generalize inner v v = C at *
```

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`InnerVS`](../../lean-minilib/Minilib/InnerProduct.lean#L25)　**實內積空間**。
- [`lsum`](../../lean-minilib/Minilib/InnerProduct.lean#L88)　有限線性組合 `Σ_{i<n} cᵢ eᵢ`。
- [`parallelogram`](../../lean-minilib/Minilib/InnerProduct.lean#L77)　**平行四邊形律**（`u − v` 寫成 `u + (−1)v`）。
- [`pythagoras`](../../lean-minilib/Minilib/InnerProduct.lean#L84)　**Pythagoras**：`⟨u,v⟩ = 0` ⇒ `‖u+v‖² = ‖u‖² + ‖v‖²`。
- [`bessel`](../../lean-minilib/Minilib/InnerProduct.lean#L119)　**Bessel 不等式**：標準正交族 `Σ_{i<n} ⟨u, eᵢ⟩² ≤ ‖u‖²`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
