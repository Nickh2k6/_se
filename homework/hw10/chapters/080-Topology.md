# 第 80 章　Topology：度量空間的開集及連續性

> [原始檔 Minilib/Topology.lean](../../lean-minilib/Minilib/Topology.lean)（187 行）
>
> 直接匯入 [Sequence](./017-Sequence.md)、[RealAnalysis](./014-RealAnalysis.md)。
>
> 本檔未新增公理。

## 本章重點

度量空間中的連續性等價於每個開集的原像都開。

## Lean 定理

[`continuous_iff_isOpen_preimage` 的原始宣告](../../lean-minilib/Minilib/Topology.lean#L70)

```lean
theorem continuous_iff_isOpen_preimage {f : X → F} :
    (∀ x, ContinuousAt f x) ↔ ∀ V : Set F, IsOpen (F := F) V → IsOpen (F := F) (fun x => f x ∈ V) := by
  constructor
  · intro hf V hV x hx
    obtain ⟨ε, hε, hb⟩ := hV (f x) hx
    obtain ⟨δ, hδ, hc⟩ := hf x ε hε
    refine ⟨δ, hδ, fun y hy => hb (f y) ?_⟩
    cases em (y = x) with
    | inl e => rw [e]; show abs (f x - f x) < ε; rw [sub_self, abs_of_nonneg (le_refl 0)]; exact hε
    | inr hne => exact hc y hne hy
  · intro h x ε hε
    obtain ⟨δ, hδ, hb⟩ := h _ (isOpen_ball (f x) ε) x
      (by show abs (f x - f x) < ε; rw [sub_self, abs_of_nonneg (le_refl 0)]; exact hε)
    exact ⟨δ, hδ, fun y _ hy => hb y hy⟩
```

## 怎麼證明

正向從目標開集取一個小球，再用連續性在原空間找到映入此球的小球。反向取以函式值為中心的開球，其原像是含原點的開集，因而提供連續性所需的距離範圍。

## 這段 Lean 語法怎麼讀

`constructor` 把可由兩個部件組成的命題拆開。若目標是 `A ↔ B`，兩個目標是正反方向。若目標是 `A ∧ B`，則分別證明 A 與 B。

## 同檔可接著讀的宣告

- [`IsOpen`](../../lean-minilib/Minilib/Topology.lean#L30)　開集：每點 `x ∈ U` 都有 `δ > 0` 使 `dist y x < δ ⇒ y ∈ U`。
- [`IsClosed`](../../lean-minilib/Minilib/Topology.lean#L65)　閉集：補集是開集。
- [`isOpen_ball`](../../lean-minilib/Minilib/Topology.lean#L52)　**開球是開集**：`{z | |z − c| < r}`。
- [`mem_of_tendsTo`](../../lean-minilib/Minilib/Topology.lean#L109)　**閉集包含其中數列的極限**。
- [`heine_borel`](../../lean-minilib/Minilib/Topology.lean#L117)　**Heine–Borel（數列版）**：有界閉集中的數列有聚點，且聚點在集合內。
- [`exists_max`](../../lean-minilib/Minilib/Topology.lean#L136)　**緊集上的最大值定理**：有界閉集 `S` 非空、`f` 在 `S` 上連續 ⇒ `f` 在 `S` 上取到最大值。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
