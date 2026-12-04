# 第 105 章　MeasureCont：測度如何通過遞增聯集

> [原始檔 Minilib/MeasureCont.lean](../../lean-minilib/Minilib/MeasureCont.lean)（147 行）
>
> 直接匯入 [Measure](./104-Measure.md)。
>
> 本檔未新增公理。

## 本章重點

可測集合列遞增時，各項的測度趨近其聯集的測度。

## Lean 定理

[`tendsTo_mono` 的原始宣告](../../lean-minilib/Minilib/MeasureCont.lean#L78)

```lean
theorem tendsTo_mono {A : Nat → Set α} (hA : ∀ n, M.meas (A n)) (h : ∀ n, A n ⊆ A (n + 1)) :
    SeqTendsTo (fun n => m.μ (A n)) (m.μ (iUnion A)) := by
  have hs := m.countable_add _ (disjointed_meas hA) (pairwise_disjointed h)
  rw [iUnion_disjointed h] at hs
  intro ε hε
  obtain ⟨N, hN⟩ := hs ε hε
  exact ⟨N, fun n hn => by
    have := hN (n + 1) (by omega); rw [m.partialSum_disjointed hA h n] at this; exact this⟩
```

## 怎麼證明

取第一項和其後每次新增的部分，得到互不相交的可測集合。它們的聯集與原集合列相同，測度可用可數可加性求出。有限部分和又正好是原集合列的某一項測度，因此所需收斂跟級數定義一致。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`disjointed`](../../lean-minilib/Minilib/MeasureCont.lean#L25)　把遞增列切成兩兩不交的「新增部分」。
- [`accum`](../../lean-minilib/Minilib/MeasureCont.lean#L108)　前 `n + 1` 個集合的聯集。
- [`tendsTo_anti`](../../lean-minilib/Minilib/MeasureCont.lean#L96)　**由上連續**：遞減列 `μ(Aₙ) → μ(⋂ Aₙ)`。
- [`iUnion_le`](../../lean-minilib/Minilib/MeasureCont.lean#L113)　**可數次可加**：`Σ μ(Aₙ) = S` ⇒ `μ(⋃ Aₙ) ≤ S`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
