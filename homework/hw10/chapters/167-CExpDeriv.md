# 第 167 章　CExpDeriv：複指數的導數等於自身

> [原始檔 Minilib/CExpDeriv.lean](../../lean-minilib/Minilib/CExpDeriv.lean)（182 行）
>
> 直接匯入 [ComplexRules](./165-ComplexRules.md)、[CExp](./064-CExp.md)、[PolyEst](./166-PolyEst.md)、[FDeriv](./156-FDeriv.md)、[TrigIneq](./067-TrigIneq.md)。
>
> 本檔未新增公理。

## 本章重點

複指數在每個複數 z 處可微，導數為 `cexp z`。

## Lean 定理

[`hasCDerivAt_cexp` 的原始宣告](../../lean-minilib/Minilib/CExpDeriv.lean#L109)

```lean
theorem hasCDerivAt_cexp (z : Complex) : HasCDerivAt cexp z (cexp z) := by
  have hpos : 0 < abs (cexp z) * 6 := by rw [abs_cexp]; exact mul_pos (exp_pos _) (by grind)
  refine of_bound hpos fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := cexp_small hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have e : cexp w - cexp z - cexp z * (w - z) = cexp z * (cexp (w - z) - 1 - (w - z)) := by
    rw [show cexp w = cexp z * cexp (w - z) by rw [← cexp_add]; congr 1; grind]; grind
  rw [e, abs_mul]
  have := mul_le_mul_right (hb (w - z) hw) (abs_nonneg (cexp z))
  grind
```

## 怎麼證明

先用實指數及三角函式在零點的導數，把 `cexp h` 逼近 `1+h`，並證明實部和虛部誤差合起來相對於 `abs h` 趨零。複指數的加法公式再把零點估計搬到任意 z。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`half`](../../lean-minilib/Minilib/CExpDeriv.lean#L123)　`1/2`（複數）。
- [`ccos`](../../lean-minilib/Minilib/CExpDeriv.lean#L134)　`ccos z = (e^{iz} + e^{−iz})/2`。
- [`cexp_small`](../../lean-minilib/Minilib/CExpDeriv.lean#L56)　**`|e^h − 1 − h| ≤ 6ε|h|`**（`|h|` 夠小）。
- [`hasCDerivAt_ccos`](../../lean-minilib/Minilib/CExpDeriv.lean#L162)　**`(cos z)' = −sin z`**。
- [`hasCDerivAt_csin`](../../lean-minilib/Minilib/CExpDeriv.lean#L169)　**`(sin z)' = cos z`**。
- [`csin_sq_add_ccos_sq`](../../lean-minilib/Minilib/CExpDeriv.lean#L176)　**`sin² z + cos² z = 1`**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
