# 第 142 章　RiemannLebesgue：高頻振盪的積分趨零

> [原始檔 Minilib/RiemannLebesgue.lean](../../lean-minilib/Minilib/RiemannLebesgue.lean)（115 行）
>
> 直接匯入 [FourierOrtho](./140-FourierOrtho.md)、[IntegralAbs](./059-IntegralAbs.md)、[TrigIneq](./067-TrigIneq.md)。
>
> 本檔未新增公理。

## 本章重點

對滿足微分與連續性條件的函式，其乘上愈來愈高頻的正弦後，在固定區間的積分趨近零。

## Lean 定理

[`riemann_lebesgue` 的原始宣告](../../lean-minilib/Minilib/RiemannLebesgue.lean#L82)

```lean
theorem riemann_lebesgue {f f' : Real → Real} {a b : Real} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f t (f' t)) (hf' : ContinuousOn f' a b) {ε : Real} (hε : 0 < ε) :
    ∃ L, 0 < L ∧ ∀ lam, L ≤ lam → abs (integral (fun x => f x * sin (lam * x)) a b) ≤ ε
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

分部積分把振盪的正弦換成餘弦，並帶出頻率分母。邊界值和導數絕對值的積分提供不依賴頻率的上界，分母再把誤差壓到任意小。

[證明開頭節錄](../../lean-minilib/Minilib/RiemannLebesgue.lean#L84)

```lean
:= by
  obtain ⟨C, hC⟩ : ∃ C, C = abs (f a) + abs (f b) + integral (fun x => abs (f' x)) a b := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    have i0 := integral_mono hab (fun x _ _ => continuousAt_const 0 x) (continuousOn_abs hf')
      (fun x _ _ => abs_nonneg (f' x))
    rw [integral_const] at i0
    have := abs_nonneg (f a); have := abs_nonneg (f b)
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`rl_bound`](../../lean-minilib/Minilib/RiemannLebesgue.lean#L55)　**Riemann–Lebesgue 估計**：`λ · |∫ₐᵇ f sin(λx)| ≤ |f(a)| + |f(b)| + ∫ₐᵇ |f'|`。
- [`abs_mul_cos_le`](../../lean-minilib/Minilib/RiemannLebesgue.lean#L29)　`|u · cos θ| ≤ |u|`。
- [`deriv_v`](../../lean-minilib/Minilib/RiemannLebesgue.lean#L37)　`v(x) = −cos(λx)/λ` 的導數是 `sin(λx)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
