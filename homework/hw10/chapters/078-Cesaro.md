# 第 78 章　Cesaro：收斂數列的算術平均

> [原始檔 Minilib/Cesaro.lean](../../lean-minilib/Minilib/Cesaro.lean)（89 行）
>
> 直接匯入 [Exp](./060-Exp.md)。
>
> 本檔未新增公理。

## 本章重點

一個數列趨近 L 時，前 n+1 項的平均也趨近 L。

## Lean 定理

[`cesaro` 的原始宣告](../../lean-minilib/Minilib/Cesaro.lean#L42)

```lean
theorem cesaro {a : Nat → Real} {L : Real} (ha : SeqTendsTo a L) :
    SeqTendsTo (fun n => partialSum a (n + 1) * inv (natCast n + 1)) L
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把每一項先減掉 L，再將和切成固定長度的前段與之後的尾段。前段只帶來固定總誤差，除以 n+1 後趨零。尾段的每一項可先控制在 ε/2 內，所以平均也足夠小。

[證明開頭節錄](../../lean-minilib/Minilib/Cesaro.lean#L43)

```lean
:= by
  intro ε hε
  have h2 : (0 : Real) < 1 + 1 := by grind
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * inv (1 + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact mul_pos hε (inv_pos h2)
  have h2δ : δ + δ = ε := by
    have : (1 + 1) * inv (1 + 1 : Real) = 1 := mul_inv_cancel _ (fun e => h2.2 e.symm)
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`abs_partialSum_tail`](../../lean-minilib/Minilib/Cesaro.lean#L27)　尾段估計：`m ≥ N` 且 `k ≥ N` 時 `|dₖ| ≤ δ` ⇒ `|Σ_{k<m} dₖ| ≤ Σ_{k<N} |dₖ| + m·δ`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
