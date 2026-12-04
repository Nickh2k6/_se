# 第 74 章　InvSquares：倒數平方級數的收斂

> [原始檔 Minilib/InvSquares.lean](../../lean-minilib/Minilib/InvSquares.lean)（66 行）
>
> 直接匯入 [Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

自然數正項的倒數平方級數收斂，而且總和不超過 2。

## Lean 定理

[`invSq_summable` 的原始宣告](../../lean-minilib/Minilib/InvSquares.lean#L56)

```lean
theorem invSq_summable : ∃ L, HasSum invSq L ∧ L ≤ 2 := by
  have hb : ∀ n, partialSum invSq n ≤ 2 := fun n => by
    rcases n with _ | m
    · show (0 : Real) ≤ 2; have := natCast_succ_pos 1; grind
    · have := partialSum_invSq_le m; have := inv_pos (natCast_succ_pos m); grind
  obtain ⟨L, hL, _⟩ := monotone_convergence (partialSum_mono invSq_nonneg) ⟨2, hb⟩
  exact ⟨L, hL, lim_le_of_le hb hL⟩
```

## 怎麼證明

把每項的倒數平方用相鄰倒數的差控制。加總後中間項逐一消去，只留下端點。部分和遞增且有上界，於是可用實數的單調收斂定理。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`invSq`](../../lean-minilib/Minilib/InvSquares.lean#L21)　`1/(k + 1)²`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
