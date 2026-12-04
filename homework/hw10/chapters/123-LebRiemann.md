# 第 123 章　LebRiemann：Lebesgue 與 Riemann 積分的一致性

> [原始檔 Minilib/LebRiemann.lean](../../lean-minilib/Minilib/LebRiemann.lean)（304 行）
>
> 直接匯入 [LIntStep](./112-LIntStep.md)、[LebesgueMeasure](./121-LebesgueMeasure.md)、[Integral](./057-Integral.md)、[IntegralTest](./122-IntegralTest.md)。
>
> 本檔未新增公理。

## 本章重點

f 在 [0,1] 上連續且非負時，限制函式 `res f` 的 Lebesgue 積分等於 f 從 0 到 1 的 Riemann 積分。`res f` 在 (0,1] 以外為零。

## Lean 定理

[`lebesgue_eq_riemann` 的原始宣告](../../lean-minilib/Minilib/LebRiemann.lean#L280)

```lean
theorem lebesgue_eq_riemann {f : Real → Real} (hf : ContinuousOn f 0 1) (h0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x) :
    HasLInt lebesgue (res f) (integral f 0 1)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

用細網格上的上、下階梯近似夾住函式。每個小區間的 Lebesgue 測度是其長度，所以階梯積分可以寫成有限和。一致連續讓上下和的差趨零，也讓這些和接近 Riemann 積分。

[證明開頭節錄](../../lean-minilib/Minilib/LebRiemann.lean#L281)

```lean
:= by
  have hm := meas_res hf h0
  obtain ⟨n1, hn1⟩ := exists_near hf (ε := 1) zero_lt_one
  obtain ⟨J, hJ, _⟩ := hasLInt_dom lebesgue hm (meas_stepF (dI_meas n1) (cu f n1 1) _) (upper_pt hn1)
    (hasLInt_step lebesgue (dI_meas n1) (cu_nonneg f n1 1) _)
  have key : J - integral f 0 1 = 0 := eq_zero_of_abs_le (K := 1 + 1) (by grind) fun ε hε => by
    obtain ⟨n, hN⟩ := exists_near hf hε
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`res`](../../lean-minilib/Minilib/LebRiemann.lean#L31)　`f·1_{(0,1]}`。
- [`dI`](../../lean-minilib/Minilib/LebRiemann.lean#L34)　二進位區間 `(k2⁻ⁿ, (k+1)2⁻ⁿ]`。
- [`meas_res`](../../lean-minilib/Minilib/LebRiemann.lean#L107)　**`res f` 可測**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
