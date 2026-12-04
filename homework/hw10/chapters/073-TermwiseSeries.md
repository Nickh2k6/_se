# 第 73 章　TermwiseSeries：何時可以逐項積分與微分

> [原始檔 Minilib/TermwiseSeries.lean](../../lean-minilib/Minilib/TermwiseSeries.lean)（266 行）
>
> 直接匯入 [IntegralAbs](./059-IntegralAbs.md)、[ExpPowBound](./071-ExpPowBound.md)、[FTC](./072-FTC.md)。
>
> 本檔未新增公理。

## 本章重點

若各項的絕對值可由一個可求和的數列統一控制，函式級數在指定區間上一致收斂。

## Lean 定理

[`mtest` 的原始宣告](../../lean-minilib/Minilib/TermwiseSeries.lean#L51)

```lean
theorem mtest {u : Nat → Real → Real} {M : Nat → Real} {a b T : Real} (hM0 : ∀ n, 0 ≤ M n)
    (hM : ∀ n y, a ≤ y → y ≤ b → abs (u n y) ≤ M n) (hS : HasSum M T) :
    ∃ f : Real → Real, UnifOnI (fun n y => partialSum (fun i => u i y) n) f a b ∧
      ∀ y, a ≤ y → y ≤ b → HasSum (fun i => u i y) (f y)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

用三角不等式把函式部分和的尾段壓在控制數列的尾和下，界線與輸入無關。完備性先給各點的極限，統一的尾界再給一致收斂。檔案另證逐項積分以及帶導數一致性條件的逐項微分。

[證明開頭節錄](../../lean-minilib/Minilib/TermwiseSeries.lean#L54)

```lean
:= by
  have hle : ∀ n, partialSum M n ≤ T := le_lim_of_mono (fun n => by show _ ≤ _ + _; have := hM0 n; grind) hS
  have hmono : ∀ n k, partialSum M n ≤ partialSum M (n + k) := fun n k => by
    induction k with
    | zero => exact LinearOrderedField.le_refl _
    | succ k ih => show _ ≤ partialSum M (n + k) + M (n + k); have := hM0 (n + k); grind
  have hcau : ∀ y, a ≤ y → y ≤ b → ∃ L, HasSum (fun i => u i y) L := fun y h1 h2 => by
```

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

## 同檔可接著讀的宣告

- [`UnifOnI`](../../lean-minilib/Minilib/TermwiseSeries.lean#L33)　在 `[a, b]` 上一致收斂。
- [`integral_unif`](../../lean-minilib/Minilib/TermwiseSeries.lean#L120)　**逐項積分**：一致收斂 ⇒ `∫ Fₙ → ∫ f`。
- [`deriv_of_unif`](../../lean-minilib/Minilib/TermwiseSeries.lean#L160)　**逐項微分**。
- [`power_series`](../../lean-minilib/Minilib/TermwiseSeries.lean#L220)　**冪級數**：`Σ |aₙ| Rⁿ < ∞` ⇒ `Σ aₙxⁿ` 在 `[−R, R]` 上一致收斂，且在 `(−R, R)` 連續。
- [`power_deriv`](../../lean-minilib/Minilib/TermwiseSeries.lean#L246)　**冪級數可以逐項微分**：再加 `Σ n|aₙ|Rⁿ⁻¹ < ∞`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
