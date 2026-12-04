# 第 169 章　SegIntAlg：線段積分的切割與距離估計

> [原始檔 Minilib/SegIntAlg.lean](../../lean-minilib/Minilib/SegIntAlg.lean)（192 行）
>
> 直接匯入 [PathIntegral](./168-PathIntegral.md)、[IntegralAbs](./059-IntegralAbs.md)、[PolyEst](./166-PolyEst.md)。
>
> 本檔未新增公理。

## 本章重點

若被積函式在線段上的模長至多為 M，沿線段積分的模長至多為 `2·M·|b−a|`。係數 2 來自分別估計實部與虛部。

## Lean 定理

[`segInt_ML` 的原始宣告](../../lean-minilib/Minilib/SegIntAlg.lean#L158)

```lean
theorem segInt_ML {f : Complex → Complex} (hf : CCont f) (a b : Complex) {M : Real}
    (hM : ∀ t, 0 ≤ t → t ≤ 1 → abs (f (seg a b t)) ≤ M) :
    abs (segInt f a b) ≤ (1 + 1) * M * abs (b - a)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把參數化的速度 `b−a` 乘進被積函式。由模長的乘法性，整個複數被積項的模長至多是 `M·|b−a|`。實部、虛部各自的絕對值都在同一界線內，分別用實積分的單調性估計。最後用 `abs_le_re_im` 將兩個分量的界相加。

[證明開頭節錄](../../lean-minilib/Minilib/SegIntAlg.lean#L160)

```lean
:= by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have cr : ContinuousOn (segRe f a b) 0 1 := fun t _ _ => (seg_cont hf a b t).1
  have ci : ContinuousOn (segIm f a b) 0 1 := fun t _ _ => (seg_cont hf a b t).2
  have bnd : ∀ t, 0 ≤ t → t ≤ 1 → abs (f (seg a b t) * (b - a)) ≤ M * abs (b - a) := fun t h1 h2 => by
    rw [abs_mul]; exact mul_le_mul_right (hM t h1 h2) (abs_nonneg _)
  have ir := le_trans _ _ _ (abs_integral_le h01 cr) (integral_mono h01 (continuousOn_abs cr)
```

## 這段 Lean 語法怎麼讀

`rw [integral_const] at ir ii` 同時在兩個分量的估計式重寫常數積分。`rw [segInt_eq] at this ⊢` 則同時改寫暫存事實 `this` 和當前證明目標 `⊢`。

## 同檔可接著讀的宣告

- [`segRe`](../../lean-minilib/Minilib/SegIntAlg.lean#L88)　沿線段的被積函數（實部、虛部）。
- [`rhalf`](../../lean-minilib/Minilib/SegIntAlg.lean#L117)　`1/2`（實數）。
- [`integral_affine`](../../lean-minilib/Minilib/SegIntAlg.lean#L40)　**仿射代換**（`α > 0`）。
- [`integral_reflect`](../../lean-minilib/Minilib/SegIntAlg.lean#L54)　**反射**：`∫₀¹ g(1 − t) dt = ∫₀¹ g`。
- [`segInt_rev`](../../lean-minilib/Minilib/SegIntAlg.lean#L98)　**反向**：`∫_{[b,a]} f = −∫_{[a,b]} f`。
- [`segInt_split`](../../lean-minilib/Minilib/SegIntAlg.lean#L131)　**中點分割**：`∫_{[a,b]} f = ∫_{[a,m]} f + ∫_{[m,b]} f`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
