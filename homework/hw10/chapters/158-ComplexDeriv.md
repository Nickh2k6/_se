# 第 158 章　ComplexDeriv：複導數與 Cauchy–Riemann 方程

> [原始檔 Minilib/ComplexDeriv.lean](../../lean-minilib/Minilib/ComplexDeriv.lean)（136 行）
>
> 直接匯入 [Complex](./062-Complex.md)。
>
> 本檔未新增公理。

## 本章重點

複函式在某點有複導數時，其實部、虛部沿兩個座標方向的偏導數符合 Cauchy–Riemann 關係。

## Lean 定理

[`cauchy_riemann` 的原始宣告](../../lean-minilib/Minilib/ComplexDeriv.lean#L84)

```lean
theorem cauchy_riemann {f : Complex → Complex} {z f' : Complex} (hf : HasCDerivAt f z f') :
    HasDerivAt (fun s => (f ⟨s, z.im⟩).re) z.re f'.re ∧ HasDerivAt (fun s => (f ⟨s, z.im⟩).im) z.re f'.im ∧
    HasDerivAt (fun s => (f ⟨z.re, s⟩).re) z.im (-f'.im) ∧ HasDerivAt (fun s => (f ⟨z.re, s⟩).im) z.im f'.re
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

複導數用一階線性近似與餘項界定義。分別讓增量沿實軸與虛軸走，再取實部與虛部。同一個複乘法在線性項中給出四個偏導數，因此產生兩條關係。

[證明開頭節錄](../../lean-minilib/Minilib/ComplexDeriv.lean#L86)

```lean
:= by
  have hz : (⟨z.re, z.im⟩ : Complex) = z := rfl
  -- 沿實軸
  have hx : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t, LinearOrderedField.abs t < δ →
      LinearOrderedField.abs ((f ⟨z.re + t, z.im⟩).re - (f ⟨z.re, z.im⟩).re - f'.re * t) ≤ ε * LinearOrderedField.abs t ∧
      LinearOrderedField.abs ((f ⟨z.re + t, z.im⟩).im - (f ⟨z.re, z.im⟩).im - f'.im * t) ≤ ε * LinearOrderedField.abs t :=
    fun ε hε => by
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`HasCDerivAt`](../../lean-minilib/Minilib/ComplexDeriv.lean#L66)　**複可微**。
- [`hasCDerivAt_sq`](../../lean-minilib/Minilib/ComplexDeriv.lean#L78)　**`(z²)' = 2z`**。
- [`hasDerivAt_of_bound`](../../lean-minilib/Minilib/ComplexDeriv.lean#L23)　以「`|g(x+t) − g(x) − ct| ≤ ε|t|`」刻劃實導數。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
