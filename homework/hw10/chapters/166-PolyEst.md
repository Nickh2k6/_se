# 第 166 章　PolyEst：複多項式的大小估計

> [原始檔 Minilib/PolyEst.lean](../../lean-minilib/Minilib/PolyEst.lean)（218 行）
>
> 直接匯入 [EVT2](./148-EVT2.md)、[Complex](./062-Complex.md)。
>
> 本檔未新增公理。

## 本章重點

對首項係數非零且至少一次的複多項式，任給下界 M，當輸入的模長夠大時，多項式值的模長就至少是 M。

## Lean 定理

[`abs_eval_ge` 的原始宣告](../../lean-minilib/Minilib/PolyEst.lean#L176)

```lean
theorem abs_eval_ge {q : Poly Complex} {k : Complex} (hk : k ≠ 0) (hq : q ≠ []) (M : Real) :
    ∃ R, 0 ≤ R ∧ ∀ z, R ≤ abs z → M ≤ abs (eval (q ++ [k]) z)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把末尾最高次項從係數串列的求值抽出，對剩下的低次多項式套係數模長和的上界。反三角不等式將最高次項的模長減去誤差，並用半徑的冪次控制相對大小。

[證明開頭節錄](../../lean-minilib/Minilib/PolyEst.lean#L177)

```lean
:= by
  have hK : 0 < abs k := ⟨abs_nonneg k, fun e => hk (abs_eq_zero e.symm)⟩
  have hS := bnd_nonneg q (zero_le_one (F := Real))
  have hkK := Field.mul_inv_cancel _ (Ne.symm hK.right)
  have hM := LinearOrderedField.abs_nonneg M
  obtain ⟨R, hR⟩ : ∃ R, R = (bnd q 1 + LinearOrderedField.abs M + 1) * Field.inv (abs k) + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`bnd`](../../lean-minilib/Minilib/PolyEst.lean#L51)　`bnd p R = Σ |aᵢ| Rⁱ`（Horner 形式）。
- [`lip`](../../lean-minilib/Minilib/PolyEst.lean#L75)　Lipschitz 常數。
- [`abs_eval_sub_le`](../../lean-minilib/Minilib/PolyEst.lean#L86)　**Lipschitz 估計**：`|p(z) − p(w)| ≤ lip p R · |z − w|`。
- [`unifOn2_abs_eval`](../../lean-minilib/Minilib/PolyEst.lean#L105)　**`|p(x + iy)|` 在矩形上一致連續**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
