# 第 151 章　PlaneCurve：平面曲線的速率、弧長與曲率

> [原始檔 Minilib/PlaneCurve.lean](../../lean-minilib/Minilib/PlaneCurve.lean)（97 行）
>
> 直接匯入 [Substitution](./130-Substitution.md)、[Sqrt](./015-Sqrt.md)。
>
> 本檔未新增公理。

## 本章重點

半徑為正的圓，其標準參數曲線的曲率等於半徑的倒數。曲率描述切線方向改變的快慢。

## Lean 定理

[`circle_curvature` 的原始宣告](../../lean-minilib/Minilib/PlaneCurve.lean#L65)

```lean
theorem circle_curvature {r : Real} (hr : 0 < r) (t : Real) :
    curvature (fun s => -(r * sin s)) (fun s => r * cos s) (fun s => -(r * cos s)) (fun s => -(r * sin s)) t
      = inv r := by
  unfold curvature; rw [circle_curvNum, circle_speed hr]
  have i := mul_inv_cancel r (fun e => hr.2 e.symm)
  have h3 : r * r * r ≠ 0 := fun e => (mul_pos (mul_pos hr hr) hr).2 e.symm
  have i3 := mul_inv_cancel (r * r * r) h3
  -- `x·r = 1` ⇒ `x = 1/r`
  have key : r * r * inv (r * r * r) * r = 1 := by rw [← i3]; grind
  calc r * r * inv (r * r * r) = r * r * inv (r * r * r) * (r * inv r) := by rw [i, mul_one]
    _ = (r * r * inv (r * r * r) * r) * inv r := by grind
    _ = inv r := by rw [key, one_mul]
```

## 怎麼證明

先算座標的一階和二階導數，再代入曲率。分子取 `x'y''−y'x''` 的絕對值，分母是速率的三次方。正弦餘弦平方和為一使速率化成半徑，剩下冪次消去。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`curvNum`](../../lean-minilib/Minilib/PlaneCurve.lean#L26)　曲率的分子 `x'y'' − y'x''`。
- [`speedSq`](../../lean-minilib/Minilib/PlaneCurve.lean#L29)　速度平方 `x'² + y'²`。
- [`circle_arcLength`](../../lean-minilib/Minilib/PlaneCurve.lean#L79)　**圓的弧長** `∫₀^θ |γ'| = rθ`。
- [`line_curvNum`](../../lean-minilib/Minilib/PlaneCurve.lean#L88)　**直線** `(a + ut, b + vt)` 的曲率為 0。
- [`graph_curvNum`](../../lean-minilib/Minilib/PlaneCurve.lean#L92)　**函數圖形** `(t, f(t))` 的曲率分子是 `f''`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
