# 第 159 章　CauchyRect：矩形邊界的 Cauchy 定理

> [原始檔 Minilib/CauchyRect.lean](../../lean-minilib/Minilib/CauchyRect.lean)（60 行）
>
> 直接匯入 [Green](./133-Green.md)、[ComplexDeriv](./158-ComplexDeriv.md)。
>
> 本檔未新增公理。

## 本章重點

當矩形上滿足對應的 Cauchy–Riemann 與正則條件，沿四邊的複積分為零。

## Lean 定理

[`cauchy_rect` 的原始宣告](../../lean-minilib/Minilib/CauchyRect.lean#L35)

```lean
theorem cauchy_rect {u v ux uy vx vy : Real → Real → Real} {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hux : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun s => u s y) x (ux x y))
    (huy : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun t => u x t) y (uy x y))
    (hvx : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun s => v s y) x (vx x y))
    (hvy : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun t => v x t) y (vy x y))
    (cr1 : ∀ x y, ux x y = vy x y) (cr2 : ∀ x y, uy x y = -vx x y)
    (hcux : UnifOn2 ux a b c d) (hcuy : UnifOn2 uy a b c d) :
    rectBoundary u (fun x y => -v x y) a b c d = 0 ∧ rectBoundary v u a b c d = 0
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把複線積分展成實部和虛部兩個線積分。對每個分量用 Green 定理，把邊界積分轉為矩形內的偏導數差。Cauchy–Riemann 方程讓兩個被積函式都等於零。

[證明開頭節錄](../../lean-minilib/Minilib/CauchyRect.lean#L42)

```lean
:= by
  constructor
  · -- `P = u`、`Q = −v`，`Qₓ = −vₓ = u_y`
    have h := green_rect (P := u) (Q := fun x y => -v x y) (Py := uy) (Qx := uy) hab hcd
      (fun x y h1 h2 h3 h4 => deriv_eq_of (deriv_neg (hvx x y h1 h2 h3 h4)) (by rw [cr2]))
      huy hcuy hcuy
    rw [show (fun x => integral (fun y => uy x y - uy x y) c d) = fun _ => integral (fun _ => (0 : Real)) c d from
```

## 這段 Lean 語法怎麼讀

`constructor` 把可由兩個部件組成的命題拆開。若目標是 `A ↔ B`，兩個目標是正反方向。若目標是 `A ∧ B`，則分別證明 A 與 B。

## 同檔可接著讀的宣告

- [`rectBoundary`](../../lean-minilib/Minilib/CauchyRect.lean#L27)　矩形邊界上 `∮ P dx + Q dy`（Green 定理的形式）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
