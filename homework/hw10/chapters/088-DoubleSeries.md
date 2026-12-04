# 第 88 章　DoubleSeries：沿對角線加總非負二重級數

> [原始檔 Minilib/DoubleSeries.lean](../../lean-minilib/Minilib/DoubleSeries.lean)（125 行）
>
> 直接匯入 [Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

依對角線走訪非負二維陣列所得的級數，可由逐列求和後的總和控制。

## Lean 定理

[`hasSum_enum_le` 的原始宣告](../../lean-minilib/Minilib/DoubleSeries.lean#L108)

```lean
theorem hasSum_enum_le (hu : ∀ i j, 0 ≤ u i j) {s : Nat → Real} (hs : ∀ i, HasSum (u i) (s i))
    {S : Real} (hS : HasSum s S) : ∃ T, HasSum (fun m => u (enum m).1 (enum m).2) T ∧ T ≤ S := by
  have hv : ∀ m, 0 ≤ u (enum m).1 (enum m).2 := fun m => hu _ _
  have hs0 : ∀ i, 0 ≤ s i := fun i => le_trans _ _ _ (partialSum_nonneg (hu i) 0)
    (le_lim_of_mono (partialSum_mono (hu i)) (hs i) 0)
  have hbd : ∀ M, partialSum (fun m => u (enum m).1 (enum m).2) M ≤ S := fun M => by
    have h1 := partialSum_le_of_le_index hv (le_tri M)
    rw [partialSum_enum_tri, diag_sum_eq] at h1
    have h2 : partialSum (fun i => partialSum (u i) (M - i)) M ≤ partialSum s M :=
      partialSum_le_termwise (fun i => le_lim_of_mono (partialSum_mono (hu i)) (hs i) (M - i)) M
    have h3 := le_lim_of_mono (partialSum_mono hs0) hS M
    exact le_trans _ _ _ h1 (le_trans _ _ _ h2 h3)
  obtain ⟨T, hT, _⟩ := monotone_convergence (partialSum_mono hv) ⟨S, hbd⟩
  exact ⟨T, hT, lim_le_of_le hbd hT⟩
```

## 怎麼證明

對角線枚舉的完整前綴剛好覆蓋一片三角形格點。有限三角形內每列的部分和不超過該列總和。非負性讓中途停止的前綴也落在這些界內，再用有界單調收斂拿到級數和。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`tri`](../../lean-minilib/Minilib/DoubleSeries.lean#L24)　`tri d = 0 + 1 + ⋯ + (d − 1) + d` 的前一項：`tri (d + 1) = tri d + (d + 1)`。
- [`step`](../../lean-minilib/Minilib/DoubleSeries.lean#L34)　沿對角線的下一個格點。
- [`enum_surj`](../../lean-minilib/Minilib/DoubleSeries.lean#L55)　**每一對都被列到**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
