# 第 79 章　JensenN：多點加權的 Jensen 不等式

> [原始檔 Minilib/JensenN.lean](../../lean-minilib/Minilib/JensenN.lean)（124 行）
>
> 直接匯入 [Convex](./055-Convex.md)、[Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

對凸函式，在加權平均點的函式值，至多是各點函式值的加權平均。

## Lean 定理

[`jensen_n` 的原始宣告](../../lean-minilib/Minilib/JensenN.lean#L59)

```lean
theorem jensen_n {f : Real → Real} {a b : Real} (hf : ConvexOn f a b) {w p : Nat → Real}
    (hw : ∀ k, 0 < w k) (hp : ∀ k, a ≤ p k ∧ p k ≤ b) (n : Nat) :
    partialSum w (n + 1) * f (partialSum (fun k => w k * p k) (n + 1) * inv (partialSum w (n + 1)))
      ≤ partialSum (fun k => w k * f (p k)) (n + 1)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

歸納時把前一批點的加權平均視為一個點，再把新增點與它合併。正權重讓分母為正，也讓平均值留在區間內，因而可套兩點凸性。

[證明開頭節錄](../../lean-minilib/Minilib/JensenN.lean#L62)

```lean
:= by
  induction n with
  | zero =>
    show ((0 : Real) + w 0) * f (((0 : Real) + w 0 * p 0) * inv ((0 : Real) + w 0)) ≤ 0 + w 0 * f (p 0)
    have hi : w 0 * inv (w 0) = 1 := mul_inv_cancel _ (fun e => (hw 0).2 e.symm)
    rw [zero_add, zero_add, zero_add, show w 0 * p 0 * inv (w 0) = p 0 by grind]; exact le_refl _
  | succ n ih =>
```

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

## 同檔可接著讀的宣告

- [`jensen_n_one`](../../lean-minilib/Minilib/JensenN.lean#L116)　**Jensen（權重和為 1）** `f(Σ wₖpₖ) ≤ Σ wₖ f(pₖ)`。
- [`convex_two`](../../lean-minilib/Minilib/JensenN.lean#L25)　凸函數的兩點形式（任意順序、`t ∈ [0, 1]`）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
