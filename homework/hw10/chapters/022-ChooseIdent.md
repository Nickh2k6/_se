# 第 22 章　ChooseIdent：二項式係數的曲棍球棒公式

> [原始檔 Minilib/ChooseIdent.lean](../../lean-minilib/Minilib/ChooseIdent.lean)（76 行）
>
> 直接匯入 [Binomial](./006-Binomial.md)。
>
> 本檔未新增公理。

## 本章重點

Pascal 三角形中固定下標 k 的一段和，等於下一排偏一格的二項式係數。

## Lean 定理

[`hockey_stick` 的原始宣告](../../lean-minilib/Minilib/ChooseIdent.lean#L26)

```lean
theorem hockey_stick (k : Nat) : ∀ n, sumN (fun i => choose i k) (n + 1) = choose (n + 1) (k + 1)
  | 0 => by show 0 + choose 0 k = choose 0 k + choose 0 (k + 1); rw [show choose 0 (k + 1) = 0 from rfl]; omega
  | n + 1 => by
    show sumN (fun i => choose i k) (n + 1) + choose (n + 1) k = choose (n + 2) (k + 1)
    rw [hockey_stick k n, choose_succ_succ (n + 1) k]; omega
```

## 怎麼證明

有限和 `sumN` 在尾端多加一項。用 Pascal 遞迴把新增的一項跟歸納假設合併，得到新的 `choose`，因此不必換成階乘再處理除法。

## 這段 Lean 語法怎麼讀

每個 `| … => …` 是一個依參數形狀選擇的證明分支。像 `n + 1` 的分支會給一個前驅索引 n，於是能把遞迴公式與較早情況的證明合在一起。

## 同檔可接著讀的宣告

- [`sumN`](../../lean-minilib/Minilib/ChooseIdent.lean#L21)　自然數的和 `f 0 + ⋯ + f (n − 1)`。
- [`sum_choose_nat`](../../lean-minilib/Minilib/ChooseIdent.lean#L44)　**`Σ_{k ≤ n} C(n, k) = 2ⁿ`**。
- [`sum_mul_choose`](../../lean-minilib/Minilib/ChooseIdent.lean#L65)　**`Σ_{k ≤ n+1} k·C(n + 1, k) = (n + 1)·2ⁿ`**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
