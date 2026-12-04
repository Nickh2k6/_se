# 第 175 章　CMeanValue：Cauchy 圓心公式與均值性質

> [原始檔 Minilib/CMeanValue.lean](../../lean-minilib/Minilib/CMeanValue.lean)（152 行）
>
> 直接匯入 [CircleInt](./174-CircleInt.md)。
>
> 本檔未新增公理。

## 本章重點

整函式在圓心的值可由圓周上的值取平均。整函式是處處複可微的函式。

## Lean 定理

[`mean_value` 的原始宣告](../../lean-minilib/Minilib/CMeanValue.lean#L95)

```lean
theorem mean_value {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex) {r : Real}
    (hr : r ≠ 0) :
    integral (fun t => (f (circ a r t)).re) 0 (pi + pi) = (pi + pi) * (f a).re ∧
      integral (fun t => (f (circ a r t)).im) 0 (pi + pi) = (pi + pi) * (f a).im
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

從 f 減掉圓心值後除以 `z−a`，在中心用導數補出連續值。這個差商可用閉路徑積分為零。將圓心常數的項移回去，再用倒數核的積分與圓參數化取得平均公式。

[證明開頭節錄](../../lean-minilib/Minilib/CMeanValue.lean#L98)

```lean
:= by
  have hc := dq_cont hd a
  have hdq : ∀ z, z ≠ a → HasCDerivAt (dq f a (f' a)) z (dq' f f' a z) := fun z hz => dq_deriv hd a _ hz
  have h0 := circInt_primitive (F := fun w => segInt (dq f a (f' a)) a w) (a := a) (r := r)
    (fun t => hasCDerivAt_prim hc hdq _) (fun t => pcont_comp (hc _) (pcont_of_curve (curve_circ a r t)))
  have e : ∀ t, dq f a (f' a) (circ a r t) * dcirc r t = I * (f (circ a r t) - f a) := fun t => by
    have hne := circ_ne (a := a) hr t
```

## 這段 Lean 語法怎麼讀

`constructor` 把可由兩個部件組成的命題拆開。若目標是 `A ↔ B`，兩個目標是正反方向。若目標是 `A ∧ B`，則分別證明 A 與 B。

## 同檔可接著讀的宣告

- [`dq`](../../lean-minilib/Minilib/CMeanValue.lean#L34)　差商。
- [`dq'`](../../lean-minilib/Minilib/CMeanValue.lean#L38)　差商在 `z ≠ a` 的導數。
- [`circInt_cauchy_center`](../../lean-minilib/Minilib/CMeanValue.lean#L133)　**Cauchy 積分公式（圓心）**：`∮_{|z−a|=r} f(z)/(z − a) dz = 2πi·f(a)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
