# 第 64 章　CExp：複指數與 Euler 公式

> [原始檔 Minilib/CExp.lean](../../lean-minilib/Minilib/CExp.lean)（138 行）
>
> 直接匯入 [Complex](./062-Complex.md)、[Trig](./063-Trig.md)。
>
> 本檔未新增公理。

## 本章重點

純虛數角的複指數等於餘弦加上 i 倍正弦。

## Lean 定理

[`cexp_I_mul` 的原始宣告](../../lean-minilib/Minilib/CExp.lean#L75)

```lean
theorem cexp_I_mul (y : Real) : cexp (I * ofReal y) = cis y :=
  ext (by simp [exp_zero]) (by simp [exp_zero])
```

## 怎麼證明

把複數分成實部和虛部，複指數由實指數乘上 `cis` 組成。純虛數的實部為零，`exp 0 = 1`。一般加法公式再用實指數加法及三角加法公式算出兩個分量。

## 這段 Lean 語法怎麼讀

`:=` 後直接放證明項時，可以把已證的定理當作函式來用，依次給它所需的參數和假設。Lean 會檢查所得證明的型別等於冒號後的命題。

## 同檔可接著讀的宣告

- [`cexp`](../../lean-minilib/Minilib/CExp.lean#L29)　複數指數：`cexp z = e^{Re z}(cos Im z + i sin Im z)`。
- [`cis`](../../lean-minilib/Minilib/CExp.lean#L32)　`cis y = cos y + i sin y`。
- [`cexp_add`](../../lean-minilib/Minilib/CExp.lean#L45)　**加法公式** `e^{z + w} = e^z e^w`。
- [`euler_formula`](../../lean-minilib/Minilib/CExp.lean#L70)　**Euler 公式** `e^{iy} = cos y + i sin y`。
- [`abs_cis`](../../lean-minilib/Minilib/CExp.lean#L90)　**`|e^{iy}| = 1`**：`cis y` 在單位圓上。
- [`abs_cexp`](../../lean-minilib/Minilib/CExp.lean#L94)　**`|e^z| = e^{Re z}`**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
