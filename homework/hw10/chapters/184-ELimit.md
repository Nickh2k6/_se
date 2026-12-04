# 第 184 章　ELimit：連續複利的自然底數極限

> [原始檔 Minilib/ELimit.lean](../../lean-minilib/Minilib/ELimit.lean)（89 行）
>
> 直接匯入 [ExpPowBound](./071-ExpPowBound.md)。
>
> 本檔未新增公理。

## 本章重點

以 `m=n+1` 避免零分母時，`(1+1/m)^m` 趨近 e。

## Lean 定理

[`tendsTo_e` 的原始宣告](../../lean-minilib/Minilib/ELimit.lean#L68)

```lean
theorem tendsTo_e : SeqTendsTo eSeq (exp 1)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

複利上界給出每項至多 e。對 log 使用下界 `log(1+1/m) ≥ 1/(m+1)`，再取指數得到朝 e 移動的下界，因此上下夾擠。

[證明開頭節錄](../../lean-minilib/Minilib/ELimit.lean#L68)

```lean
:= by
  intro ε hε
  have he := exp_pos 1
  obtain ⟨N, hN⟩ := archimedean (exp 1 * inv ε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨lo, hi⟩ := eSeq_bounds n
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 + 1 := ⟨_, rfl⟩
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`eSeq`](../../lean-minilib/Minilib/ELimit.lean#L25)　`(1 + 1/(n + 1))ⁿ⁺¹`。
- [`eSeq_bounds`](../../lean-minilib/Minilib/ELimit.lean#L28)　`e·(1 − 1/(n + 2)) ≤ uₙ ≤ e`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
