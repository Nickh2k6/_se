# 第 63 章　Trig：以冪級數定義正弦與餘弦

> [原始檔 Minilib/Trig.lean](../../lean-minilib/Minilib/Trig.lean)（260 行）
>
> 直接匯入 [Exp](./060-Exp.md)。
>
> 本檔未新增公理。

## 本章重點

正弦與餘弦滿足加法公式。

## Lean 定理

[`sin_add_cos_add` 的原始宣告](../../lean-minilib/Minilib/Trig.lean#L225)

```lean
theorem sin_add_cos_add (x y : Real) :
    sin (x + y) = sin x * cos y + cos x * sin y ∧
    cos (x + y) = cos x * cos y - sin x * sin y
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

固定 y，將兩條待證的等式各取左減右，得到 F、G。求導後有 `F′=G` 與 `G′=−F`，所以 `F²+G²` 的導數為零。這個平方和在 0 為零，便處處為零，因此兩個差都消失。

[證明開頭節錄](../../lean-minilib/Minilib/Trig.lean#L227)

```lean
:= by
  let F := fun t => sin (t + y) - (sin t * cos y + cos t * sin y)
  let G := fun t => cos (t + y) - (cos t * cos y - sin t * sin y)
  have hin : ∀ t, HasDerivAt (fun t => t + y) t 1 := fun t =>
    deriv_eq_of (deriv_add (deriv_id t) (deriv_const y t)) (add_zero 1)
  have hF : ∀ t, HasDerivAt F t (G t) := fun t => by
    refine deriv_eq_of (deriv_sub (deriv_comp (g := sin) (hin t) (deriv_sin (t + y)))
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`psum`](../../lean-minilib/Minilib/Trig.lean#L28)　級數和（收斂時取極限，否則為 `0`）。
- [`cs`](../../lean-minilib/Minilib/Trig.lean#L172)　係數 `(sin, cos)`：`(0, 1), (1, 0), (0, −1), (−1, 0), …`。
- [`deriv_psum`](../../lean-minilib/Minilib/Trig.lean#L105)　**逐項微分**：`|aₙ| ≤ 1` ⇒ `(Σ aₙ xⁿ/n!)' = Σ aₙ₊₁ xⁿ/n!`。
- [`deriv_sin`](../../lean-minilib/Minilib/Trig.lean#L195)　**`sin' = cos`**。
- [`deriv_cos`](../../lean-minilib/Minilib/Trig.lean#L199)　**`cos' = −sin`**。
- [`sin_sq_add_cos_sq`](../../lean-minilib/Minilib/Trig.lean#L207)　**`sin² x + cos² x = 1`**：導數 `2 sin cos − 2 cos sin = 0`，且在 `0` 的值為 `1`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
