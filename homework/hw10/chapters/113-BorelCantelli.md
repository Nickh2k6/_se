# 第 113 章　BorelCantelli：發生無限多次的事件何時為零測

> [原始檔 Minilib/BorelCantelli.lean](../../lean-minilib/Minilib/BorelCantelli.lean)（68 行）
>
> 直接匯入 [MeasureCont](./105-MeasureCont.md)。
>
> 本檔未新增公理。

## 本章重點

若一列可測集合的測度和收斂，落在其中無限多個集合的點所成的集合測度為零。

## Lean 定理

[`borel_cantelli` 的原始宣告](../../lean-minilib/Minilib/BorelCantelli.lean#L47)

```lean
theorem borel_cantelli {A : Nat → Set α} (hA : ∀ n, M.meas (A n)) {S : Real}
    (hS : HasSum (fun n => m.μ (A n)) S) : m.μ (limsupSet A) = 0 := by
  have hT : ∀ n, M.meas (iUnion fun k => A (n + k)) := fun n => M.iUnion_meas _ (fun k => hA (n + k))
  have hL : M.meas (limsupSet A) := M.iInter_meas _ hT
  -- `μ(limsup) ≤ S − Σ_{k<n} μ(Aₖ)`
  have hle : ∀ n, m.μ (limsupSet A) ≤ S - partialSum (fun k => m.μ (A k)) n := fun n => by
    have h1 := m.mono hL (hT n) (fun a ha => ha n)
    have h2 := m.iUnion_le (fun k => hA (n + k)) (hasSum_tail hS n)
    exact le_trans _ _ _ h1 h2
  have h0 := m.nonneg _ hL
  -- 右邊 → 0
  refine le_antisymm _ _ (Classical.byContradiction fun hpos => ?_) h0
  have hp : 0 < m.μ (limsupSet A) := lt_of_not_ge hpos
  obtain ⟨N, hN⟩ := hS _ hp
  have := hN N (Nat.le_refl N); have := hle N
  grind [LinearOrderedField.abs]
```

## 怎麼證明

無限次落入的集合包含於每個尾段聯集。可數次可加性把尾段聯集的測度壓在測度尾和下。尾和趨零，因此這個集合的非負測度只能等於零。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`limsupSet`](../../lean-minilib/Minilib/BorelCantelli.lean#L25)　`limsup Aₙ = ⋂ₙ ⋃ₖ A_{n+k}`。
- [`hasSum_tail`](../../lean-minilib/Minilib/BorelCantelli.lean#L30)　尾部級數 `Σ_k u_{n+k} = S − Σ_{k<n} uₖ`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
