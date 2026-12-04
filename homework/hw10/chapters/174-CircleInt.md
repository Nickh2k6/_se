# 第 174 章　CircleInt：沿圓周積分與圓心的倒數核

> [原始檔 Minilib/CircleInt.lean](../../lean-minilib/Minilib/CircleInt.lean)（319 行）
>
> 直接匯入 [CPrimitive](./173-CPrimitive.md)、[Pi](./065-Pi.md)。
>
> 本檔未新增公理。

## 本章重點

繞指定圓周正向一圈，積分 `1/(z−a)` 得 `2πi`，其中 a 是圓心。定理對參數 r 只要求 `r ≠ 0`。

## Lean 定理

[`circInt_inv_center` 的原始宣告](../../lean-minilib/Minilib/CircleInt.lean#L299)

```lean
theorem circInt_inv_center (a : Complex) {r : Real} (hr : r ≠ 0) :
    circInt (fun z => Field.inv (z - a)) a r = ofReal (pi + pi) * I
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

用實參數把圓寫成 `a+r·cis t`。乘上路徑的導數後，倒數的 `r·cis t` 和切向速度中的相同因子消去，留下常數 i，將它對一圈參數積分。

[證明開頭節錄](../../lean-minilib/Minilib/CircleInt.lean#L300)

```lean
:= by
  have hc : ∀ t, cis t ≠ 0 := fun t e => by
    have := abs_cis t; rw [e, abs_zero] at this; exact zero_ne_one this
  have hrc : ∀ t, ofReal r * cis t ≠ 0 := fun t e => by
    rcases Field.mul_eq_zero _ _ e with h | h
    · exact hr (by have := congrArg Complex.re h; exact this)
    · exact hc t h
```

## 這段 Lean 語法怎麼讀

`show` 把目標寫成展開後較容易對照的式子，Lean 會檢查新舊目標在定義上相同。`fun x => …` 建立一個接收 x 的函式，也能用於給出「對任意 x」的證明。

## 同檔可接著讀的宣告

- [`PCont`](../../lean-minilib/Minilib/CircleInt.lean#L25)　實參數複值函數在 `t` 連續。
- [`HasCurveDeriv`](../../lean-minilib/Minilib/CircleInt.lean#L29)　實參數複值函數的導數。
- [`circInt_primitive`](../../lean-minilib/Minilib/CircleInt.lean#L224)　**在圓周上有原函數 ⇒ `∮ f = 0`**。
- [`hasCDerivAt_inv`](../../lean-minilib/Minilib/CircleInt.lean#L250)　**`(1/z)' = −1/z²`**（`w ≠ 0`）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
