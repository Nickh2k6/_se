# 第 87 章　NormedSpace：賦範向量空間與完備性

> [原始檔 Minilib/NormedSpace.lean](../../lean-minilib/Minilib/NormedSpace.lean)（213 行）
>
> 直接匯入 [Sequence](./017-Sequence.md)。
>
> 本檔未新增公理。

## 本章重點

在賦範空間裡，收斂數列是 Cauchy 數列，也就是後面的任兩項能靠得任意近。

## Lean 定理

[`cauchy_of_tendsto` 的原始宣告](../../lean-minilib/Minilib/NormedSpace.lean#L141)

```lean
theorem cauchy_of_tendsto {u : Nat → V} {L : V} (h : Tendsto u L) : Cauchy u := fun ε hε => by
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
  obtain ⟨N, hN⟩ := h _ (mul_pos hε (inv_pos h2))
  refine ⟨N, fun m n hm hn => ?_⟩
  have t := norm_sub_le (u m) L (u n)
  rw [norm_sub_comm L (u n)] at t
  have a := hN m hm; have b := hN n hn
  have e : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
    have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) := by grind
    rw [this, i2, mul_one]
  grind
```

## 怎麼證明

對 ε 選 ε/2 作為距離極限的誤差，在兩個索引都超過 N 時，以極限作為中繼點套三角不等式。檔案也將每個 Cauchy 數列都能收斂的條件命名為完備。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`NormedVS`](../../lean-minilib/Minilib/NormedSpace.lean#L23)　**實賦範向量空間**。
- [`sub`](../../lean-minilib/Minilib/NormedSpace.lean#L47)　`u − v`。
- [`abs_norm_sub_le`](../../lean-minilib/Minilib/NormedSpace.lean#L91)　**反三角不等式** `|‖u‖ − ‖v‖| ≤ ‖u − v‖`。
- [`tendsto_unique`](../../lean-minilib/Minilib/NormedSpace.lean#L123)　**極限唯一**。
- [`BoundedLinear.lipschitz`](../../lean-minilib/Minilib/NormedSpace.lean#L165)　**有界 ⇒ Lipschitz**：`‖Tu − Tv‖ ≤ C‖u − v‖`。
- [`BoundedLinear.comp`](../../lean-minilib/Minilib/NormedSpace.lean#L170)　**合成**：界相乘。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
