# 第 141 章　FourierBessel：Fourier 係數的 Bessel 不等式

> [原始檔 Minilib/FourierBessel.lean](../../lean-minilib/Minilib/FourierBessel.lean)（134 行）
>
> 直接匯入 [FourierOrtho](./140-FourierOrtho.md)、[InnerProduct](./089-InnerProduct.md)。
>
> 本檔未新增公理。

## 本章重點

連續函式與指定的標準正交三角函式作內積後，有限個係數的平方和不超過原函式的平方積分。

## Lean 定理

[`fourier_bessel` 的原始宣告](../../lean-minilib/Minilib/FourierBessel.lean#L127)

```lean
theorem fourier_bessel (f : CFun) (n : Nat) :
    Series.partialSum (fun k => InnerVS.inner f (trigBasis k) * InnerVS.inner f (trigBasis k)) n
      ≤ integral (fun x => f.1 x * f.1 x) 0 (pi + pi) :=
  InnerVS.bessel trigBasis trigBasis_orth f n
```

## 怎麼證明

把函式內積定義為乘積的積分，先證明正定性。用三角函式的正交積分和 √π 做正規化，於是每個基底的內積自己為一。最後套內積空間版 Bessel 不等式。

## 這段 Lean 語法怎麼讀

`:=` 後直接放證明項時，可以把已證的定理當作函式來用，依次給它所需的參數和假設。Lean 會檢查所得證明的型別等於冒號後的命題。

## 同檔可接著讀的宣告

- [`CFun`](../../lean-minilib/Minilib/FourierBessel.lean#L23)　處處連續的實函數。
- [`trigShape`](../../lean-minilib/Minilib/FourierBessel.lean#L72)　三角基底的「形狀」：偶數下標 `sin((m+1)x)`、奇數下標 `cos((m+1)x)`。
- [`integral_cos_sq_nat`](../../lean-minilib/Minilib/FourierBessel.lean#L58)　**`∫₀^{2π} cos²(nx) = π`**（`n ≥ 1`）。
- [`trigBasis_orth`](../../lean-minilib/Minilib/FourierBessel.lean#L106)　**三角函數系是標準正交的**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
