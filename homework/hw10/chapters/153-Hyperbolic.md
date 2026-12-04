# 第 153 章　Hyperbolic：Poincaré 上半平面的不變量

> [原始檔 Minilib/Hyperbolic.lean](../../lean-minilib/Minilib/Hyperbolic.lean)（75 行）
>
> 直接匯入 [Geometry](./150-Geometry.md)。
>
> 本檔未新增公理。

## 本章重點

上半平面兩點的雙曲幾何不變量，在該檔指定的反演下保持相等。

## Lean 定理

[`invert_invariant` 的原始宣告](../../lean-minilib/Minilib/Hyperbolic.lean#L53)

```lean
theorem invert_invariant : Invariant invert
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

先證反演後的點仍在上半平面，使高度和平方模分母為正。將反演座標代入距離平方及高度乘積，交叉相乘後整理相同的因子，得到不變量相等。

[證明開頭節錄](../../lean-minilib/Minilib/Hyperbolic.lean#L53)

```lean
:= fun z w hz hw => by
  have hn1 : 0 < z.1 * z.1 + z.2 * z.2 := by have := sq_nonneg z.1; have := mul_pos hz hz; grind
  have hn2 : 0 < w.1 * w.1 + w.2 * w.2 := by have := sq_nonneg w.1; have := mul_pos hw hw; grind
  have i1 := mul_inv_cancel _ (fun e => hn1.2 e.symm)
  have i2 := mul_inv_cancel _ (fun e => hn2.2 e.symm)
  unfold dsq invert
  generalize inv (z.1 * z.1 + z.2 * z.2) = u at i1
```

## 這段 Lean 語法怎麼讀

`show` 把目標寫成展開後較容易對照的式子，Lean 會檢查新舊目標在定義上相同。`fun x => …` 建立一個接收 x 的函式，也能用於給出「對任意 x」的證明。

## 同檔可接著讀的宣告

- [`dsq`](../../lean-minilib/Minilib/Hyperbolic.lean#L24)　`|z − w|²`。
- [`Invariant`](../../lean-minilib/Minilib/Hyperbolic.lean#L27)　`Δ` 在變換 `T` 下不變（交叉相乘形式）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
