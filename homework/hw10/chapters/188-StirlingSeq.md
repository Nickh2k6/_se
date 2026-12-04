# 第 188 章　StirlingSeq：控制階乘對數的修正量

> [原始檔 Minilib/StirlingSeq.lean](../../lean-minilib/Minilib/StirlingSeq.lean)（94 行）
>
> 直接匯入 [LogBounds](./187-LogBounds.md)、[InvSquares](./074-InvSquares.md)、[EIrrational](./101-EIrrational.md)。
>
> 本檔未新增公理。

## 本章重點

取去主要成長項後的階乘對數數列會收斂。

## Lean 定理

[`stirling_converges` 的原始宣告](../../lean-minilib/Minilib/StirlingSeq.lean#L76)

```lean
theorem stirling_converges : ∃ D, SeqTendsTo stirD D := by
  obtain ⟨L, hL, hL2⟩ := invSq_summable
  -- `−Dₙ` 遞增、有上界 `−D₀ + 2`
  have hmono : ∀ n, -stirD n ≤ -stirD (n + 1) := fun n => by have := (stirD_diff n).1; grind
  have hb : ∀ n, stirD 0 - stirD n ≤ partialSum invSq n := fun n => by
    induction n with
    | zero => show stirD 0 - stirD 0 ≤ 0; grind
    | succ n ih => show _ ≤ partialSum invSq n + invSq n; have := (stirD_diff n).2; grind
  have hbd : ∀ n, -stirD n ≤ -stirD 0 + (1 + 1) := fun n => by
    have := hb n; have := le_lim_of_mono (partialSum_mono invSq_nonneg) hL n; grind
  obtain ⟨E, hE, _⟩ := monotone_convergence hmono ⟨_, hbd⟩
  refine ⟨-E, ?_⟩
  have := seq_neg hE
  have e : (fun n => -(-stirD n)) = stirD := funext fun n => neg_neg _
  rwa [e] at this
```

## 怎麼證明

先由階乘遞迴算出 `stirD n − stirD (n+1)`，並用 `stirD_diff` 證這個下降量非負且不超過倒數平方項。對 n 歸納，將總下降量交給 `partialSum invSq n` 控制，因此 `−stirD` 遞增而有上界。套 `monotone_convergence` 取得極限後，再用 `seq_neg` 取回原數列的極限。

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

## 同檔可接著讀的宣告

- [`stirD`](../../lean-minilib/Minilib/StirlingSeq.lean#L26)　`Dₙ = 2 log(m!) − (2m + 1) log m + 2m`（`m = n + 1`）。
- [`stirD_diff`](../../lean-minilib/Minilib/StirlingSeq.lean#L42)　**`0 ≤ Dₙ − Dₙ₊₁ ≤ 1/(n+1)²`**。
- [`log_fact_succ`](../../lean-minilib/Minilib/StirlingSeq.lean#L34)　`log((m + 1)!) = log(m!) + log(m + 1)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
