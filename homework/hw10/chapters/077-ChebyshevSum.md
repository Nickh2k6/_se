# 第 77 章　ChebyshevSum：同向排序數列的 Chebyshev 和不等式

> [原始檔 Minilib/ChebyshevSum.lean](../../lean-minilib/Minilib/ChebyshevSum.lean)（50 行）
>
> 直接匯入 [Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

兩列實數若各自遞增，對應項乘積的總和乘項數，至少有原本兩列總和的乘積那麼大。

## Lean 定理

[`chebyshev_sum` 的原始宣告](../../lean-minilib/Minilib/ChebyshevSum.lean#L32)

```lean
theorem chebyshev_sum {a b : Nat → Real} (ha : ∀ i j, i ≤ j → a i ≤ a j) (hb : ∀ i j, i ≤ j → b i ≤ b j)
    (n : Nat) : partialSum a n * partialSum b n ≤ natCast n * partialSum (fun k => a k * b k) n := by
  induction n with
  | zero => show (0 : Real) * 0 ≤ 0 * 0; exact le_refl _
  | succ n ih =>
    show (partialSum a n + a n) * (partialSum b n + b n)
      ≤ (natCast n + 1) * (partialSum (fun k => a k * b k) n + a n * b n)
    -- 同向單調：對所有 `k`，`(aₙ − aₖ)(bₙ − bₖ) ≥ 0`
    have hterm : ∀ k, 0 ≤ (a n - a k) * (b n - b k) := fun k => by
      rcases Nat.le_total k n with h | h
      · exact mul_nonneg (by have := ha k n h; grind) (by have := hb k n h; grind)
      · exact mul_nonneg_of_nonpos (by have := ha n k h; grind) (by have := hb n k h; grind)
    have hnn := partialSum_nonneg hterm n
    rw [partialSum_cross] at hnn
    grind
```

## 怎麼證明

實作對項數歸納。加入第 n 項時，比較新加入的 `a n`、`b n` 與舊索引 k，兩個差同號，乘積非負。把這批乘積加總，用 `partialSum_cross` 展開，得到正好能與歸納假設併用的交叉項不等式。

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
