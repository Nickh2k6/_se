# 第 12 章　Real：實數的公理與完備性

> [原始檔 Minilib/Real.lean](../../lean-minilib/Minilib/Real.lean)（259 行）
>
> 直接匯入 [Grind](./005-Grind.md)、[Set](./011-Set.md)。
>
> 本檔新增三條公理，分別是 `Real`、`instLinearOrderedFieldReal` 和 `completeness`。

## 本章重點

定理保證有一個實數的平方等於 2。證明實際選到非負的見證。實數型別、有序域和完備性在此檔以公理宣告。

## Lean 定理

[`sqrt2_exists` 的原始宣告](../../lean-minilib/Minilib/Real.lean#L225)

```lean
theorem sqrt2_exists : ∃ L : Real, sq L = 2 := by
  have h0S : (0 : Real) ∈ sqrtTwoSet := ⟨le_refl 0, by unfold sq; grind⟩
  have hSne : ∃ x, x ∈ sqrtTwoSet := ⟨0, h0S⟩
  have hSbd : ∃ b, ∀ y ∈ sqrtTwoSet, y ≤ b := ⟨2, fun y (hy : 0 ≤ y ∧ sq y < 2) =>
    le_of_not_lt fun h2y => by have := two_lt_sq_of_le (le_of_lt h2y); grind⟩
  obtain ⟨L, hL⟩ := completeness sqrtTwoSet hSne hSbd
  have hL0 : (0 : Real) ≤ L := hL.left 0 h0S
  exact ⟨L, le_antisymm (sq L) 2 (le_of_not_lt (sqrt2_not_gt hL0 hSne hSbd hL))
    (le_of_not_lt (sqrt2_not_lt hL0 hL))⟩
```

## 怎麼證明

以 `sqrtTwoSet` 收集平方嚴格小於 2 的非負數。它含 0，且以 2 為上界，所以 `completeness` 給出最小上界 L。若 L 的平方偏小，`sqrt2_not_lt` 會找到更大的集合元素。若偏大，`sqrt2_not_gt` 會找到更小的上界。排除兩種嚴格不等式後，`le_antisymm` 合成等式。

## 這段 Lean 語法怎麼讀

`obtain ⟨L, hL⟩` 從存在命題取出最小上界和性質。`hL.left` 是它為上界的證明，套在集合裡的 0 上便得 L 非負。最後的 `⟨L, …⟩` 把同一個 L 連同平方等式送回存在命題。

## 同檔可接著讀的宣告

- [`Real`](../../lean-minilib/Minilib/Real.lean#L22)　實數型別（公理化）。
- [`instLinearOrderedFieldReal`](../../lean-minilib/Minilib/Real.lean#L25)　實數的有序域結構（公理）。
- [`archimedean`](../../lean-minilib/Minilib/Real.lean#L125)　**Archimedean 性質**：每個實數嚴格小於某個自然數的嵌入 （完備性公理的第一次兌現）。
- [`exists_lt_of_sup`](../../lean-minilib/Minilib/Real.lean#L147)　**上確界刻劃**：若 `L` 是非空有上界集合 `s` 的最小上界，則對任意 `ε > 0` 存在 `x ∈ s` 使 `L − ε < x`（ε-δ 時代的地基）。
- [`bernoulli`](../../lean-minilib/Minilib/Real.lean#L239)　**Bernoulli 不等式**：`x ≥ −1` ⇒ `(1 + x)ⁿ ≥ 1 + n·x`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
