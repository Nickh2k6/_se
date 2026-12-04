# 第 197 章　ExpLimit：一般指數的複利極限

> [原始檔 Minilib/ExpLimit.lean](../../lean-minilib/Minilib/ExpLimit.lean)（96 行）
>
> 直接匯入 [FactUpper](./196-FactUpper.md)。
>
> 本檔未新增公理。

## 本章重點

對任意實數 x，把 x 平均分到 m 期並複利，`(1+x/m)^m` 趨近 `exp x`。

## Lean 定理

[`tendsTo_compound` 的原始宣告](../../lean-minilib/Minilib/ExpLimit.lean#L67)

```lean
theorem tendsTo_compound (x : Real) : SeqTendsTo (compoundSeq x) (exp x)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

令 m 夠大使每期底數可用正數的對數估計，並控制 `x/m`。上界用 `1+y ≤ exp y`，下界由對數計出的誤差隨 m 增大而消失。指數連續性把下界拉到同一個極限。

[證明開頭節錄](../../lean-minilib/Minilib/ExpLimit.lean#L67)

```lean
:= by
  intro ε hε
  have hex := exp_pos x
  obtain ⟨N, hN⟩ := archimedean (x * x * exp x * inv ε + LinearOrderedField.abs x)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 := ⟨_, rfl⟩
  have hNn := natCast_le_natCast hn
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`compoundSeq`](../../lean-minilib/Minilib/ExpLimit.lean#L25)　`(1 + x/(n + 1))ⁿ⁺¹`。
- [`compoundSeq_bounds`](../../lean-minilib/Minilib/ExpLimit.lean#L28)　`|x| ≤ m` ⇒ `(1 − x·y)·eˣ ≤ (1 + y)ᵐ ≤ eˣ`，`y = x/m`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
