# 第 168 章　PathIntegral：線段、折線和原函式

> [原始檔 Minilib/PathIntegral.lean](../../lean-minilib/Minilib/PathIntegral.lean)（176 行）
>
> 直接匯入 [ComplexRules](./165-ComplexRules.md)、[FTC](./072-FTC.md)。
>
> 本檔未新增公理。

## 本章重點

如果複函式在路徑上給出原函式的導數，沿線段積分等於原函式在兩個端點的差。

## Lean 定理

[`segInt_primitive` 的原始宣告](../../lean-minilib/Minilib/PathIntegral.lean#L134)

```lean
theorem segInt_primitive {F f : Complex → Complex} (hF : ∀ z, HasCDerivAt F z (f z)) (hf : CCont f)
    (a b : Complex) : segInt f a b = F b - F a := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have hr := ftc2 (F := fun s => (F (seg a b s)).re) h01
    (fun t _ _ => continuousAt_of_deriv (deriv_along_seg a b t (hF _)).1)
    (fun t _ _ => (deriv_along_seg a b t (hF _)).1) (fun t _ _ => (seg_cont hf a b t).1)
  have hi := ftc2 (F := fun s => (F (seg a b s)).im) h01
    (fun t _ _ => continuousAt_of_deriv (deriv_along_seg a b t (hF _)).2)
    (fun t _ _ => (deriv_along_seg a b t (hF _)).2) (fun t _ _ => (seg_cont hf a b t).2)
  simp only [seg_zero, seg_one] at hr hi
  exact ext hr hi
```

## 怎麼證明

將線段參數化成 `a+t(b−a)`，把複導數沿實參數的變化拆成兩個實導數。對實部和虛部分別用微積分基本定理，再合回複數。

## 這段 Lean 語法怎麼讀

`:= by` 讓 Lean 進入證明模式。策略指令以目前的假設和要證的結論為輸入，逐步把結論化為更小的目標。

## 同檔可接著讀的宣告

- [`CCont`](../../lean-minilib/Minilib/PathIntegral.lean#L24)　複函數處處連續。
- [`seg`](../../lean-minilib/Minilib/PathIntegral.lean#L28)　線段的參數化 `a + t(b − a)`。
- [`polyInt_primitive`](../../lean-minilib/Minilib/PathIntegral.lean#L157)　**伸縮**：有原函數時，折線積分 `= F(終點) − F(起點)`。
- [`polyInt_closed`](../../lean-minilib/Minilib/PathIntegral.lean#L165)　**有原函數 ⇒ 沿閉折線的積分為 0**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
