# 第 76 章　AMHM：算術平均與調和平均

> [原始檔 Minilib/AMHM.lean](../../lean-minilib/Minilib/AMHM.lean)（56 行）
>
> 直接匯入 [Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

有限個正數的和乘上它們的倒數和，至少是項數平方。

## Lean 定理

[`am_hm` 的原始宣告](../../lean-minilib/Minilib/AMHM.lean#L43)

```lean
theorem am_hm {a : Nat → Real} (ha : ∀ k, 0 < a k) (n : Nat) :
    natCast n * natCast n ≤ partialSum a n * partialSum (fun k => inv (a k)) n := by
  induction n with
  | zero => show (0 : Real) * 0 ≤ 0 * 0; exact le_refl _
  | succ n ih =>
    show (natCast n + 1) * (natCast n + 1)
      ≤ (partialSum a n + a n) * (partialSum (fun k => inv (a k)) n + inv (a n))
    have hc := cross_sum_ge ha (ha n) n
    have ia : a n * inv (a n) = 1 := mul_inv_cancel _ (fun e => (ha n).2 e.symm)
    grind
```

## 怎麼證明

先從 `(a−x)² ≥ 0` 得到 `a/x+x/a ≥ 2`。把這個成對下界累積到交叉和裡，兩種比值總和整理成原本兩個和的乘積。

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
