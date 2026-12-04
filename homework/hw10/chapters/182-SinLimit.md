# 第 182 章　SinLimit：正弦差商在零點的極限

> [原始檔 Minilib/SinLimit.lean](../../lean-minilib/Minilib/SinLimit.lean)（69 行）
>
> 直接匯入 [PiBounds](./181-PiBounds.md)。
>
> 本檔未新增公理。

## 本章重點

x 趨近零時，去心差商 `sin x/x` 趨近 1。去心表示考慮 x 不等於極限中心。

## Lean 定理

[`tendsTo_sin_div` 的原始宣告](../../lean-minilib/Minilib/SinLimit.lean#L52)

```lean
theorem tendsTo_sin_div : TendsTo (fun x => sin x * inv x) 0 1 := by
  intro ε hε
  have key : ∀ δ : Real, 0 < δ → δ ≤ 1 → δ ≤ ε →
      ∀ x, x ≠ 0 → LinearOrderedField.abs x < δ → LinearOrderedField.abs (sin x * inv x - 1) < ε := by
    intro δ _ h1 h2 x hx hd
    have hb := sin_div_bound hx
    have ha := abs_nonneg x
    have hsq : x * x = LinearOrderedField.abs x * LinearOrderedField.abs x := by
      rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg x)]
    have := mul_le_mul_right (show LinearOrderedField.abs x ≤ 1 by grind) ha
    grind
  by_cases h : ε ≤ 1
  · exact ⟨ε, hε, fun x hx hd => key ε hε h (le_refl ε) x hx (by rw [dist_eq_abs, sub_zero] at hd; exact hd)⟩
  · exact ⟨1, zero_lt_one, fun x hx hd => key 1 zero_lt_one (le_refl 1) (by grind) x hx (by rw [dist_eq_abs, sub_zero] at hd; exact hd)⟩
```

## 怎麼證明

先用正弦的低次多項式上下界將誤差壓在 `x²` 下，負 x 用正弦的奇性搬回正 x。最後選夠小的 δ，便可讓這個平方誤差小於指定 ε。

## 這段 Lean 語法怎麼讀

`show` 把目標寫成展開後較容易對照的式子，Lean 會檢查新舊目標在定義上相同。`fun x => …` 建立一個接收 x 的函式，也能用於給出「對任意 x」的證明。

## 同檔可接著讀的宣告

- [`sin_div_bound`](../../lean-minilib/Minilib/SinLimit.lean#L22)　`x ≠ 0` ⇒ `|sin x / x − 1| ≤ x²`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
