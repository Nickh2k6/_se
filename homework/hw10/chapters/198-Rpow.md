# 第 198 章　Rpow：正底數的實數次方

> [原始檔 Minilib/Rpow.lean](../../lean-minilib/Minilib/Rpow.lean)（67 行）
>
> 直接匯入 [ExpPowBound](./071-ExpPowBound.md)。
>
> 本檔未新增公理。

## 本章重點

先取 y 次方再取 z 次方，等於取乘積指數。Lean 的 `rpow_mul` 對 x、y、z 都沒有正值假設，因為展開後只需要 `log (exp t) = t`。

## Lean 定理

[`rpow_mul` 的原始宣告](../../lean-minilib/Minilib/Rpow.lean#L40)

```lean
theorem rpow_mul (x y z : Real) : rpow (rpow x y) z = rpow x (y * z) := by
  unfold rpow; rw [log_exp]; congr 1; grind
```

## 怎麼證明

展開 `rpow x y = exp (y·log x)`，左邊的內層恰是指數函式，`rw [log_exp]` 取消外加的 log。`congr 1` 把兩個 exp 值相等化成指數相等，再用 `grind` 整理乘法順序。若用到反方向的 `exp (log x)=x`，例如 `rpow_natCast`，定理就會另外要求正底數。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`rpow`](../../lean-minilib/Minilib/Rpow.lean#L23)　**實數次方** `xʸ = exp(y·log x)`（只在 `x > 0` 時有意義）。
- [`rpow_add`](../../lean-minilib/Minilib/Rpow.lean#L36)　**`x^{y+z} = xʸ·xᶻ`**。
- [`mul_rpow`](../../lean-minilib/Minilib/Rpow.lean#L44)　**`(xy)ᶻ = xᶻ·yᶻ`**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
