# 第 81 章　GenTopology：一般拓樸中的緊緻性

> [原始檔 Minilib/GenTopology.lean](../../lean-minilib/Minilib/GenTopology.lean)（196 行）
>
> 直接匯入 [Topology](./080-Topology.md)。
>
> 本檔未新增公理。

## 本章重點

連續函式會把緊緻集合映成緊緻集合。緊緻在此指每個開覆蓋都能縮成有限子覆蓋。

## Lean 定理

[`compact_image` 的原始宣告](../../lean-minilib/Minilib/GenTopology.lean#L96)

```lean
theorem compact_image {T : TopSpace α} {T' : TopSpace β} {f : α → β} (hf : Continuous T T' f)
    {K : Set α} (hK : T.IsCompact K) : T'.IsCompact (image f K)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把覆蓋像的每個開集合取原像，得到 K 的開覆蓋。用 K 的緊緻性挑出有限個原像，再逐一選回對應的目標開集。對像中的點，先找它在 K 中的來源，再用有限原像覆蓋找到一個含它的目標開集。

[證明開頭節錄](../../lean-minilib/Minilib/GenTopology.lean#L97)

```lean
:= by
  intro S hS hcov
  -- 原像覆蓋 `K`
  obtain ⟨L, hL, hKL⟩ := hK (fun U => ∃ V, S V ∧ U = preimage f V)
    (fun U ⟨V, hV, e⟩ => e ▸ hf V (hS V hV))
    (fun a ha => by
      obtain ⟨V, hV, hfa⟩ := hcov ⟨a, ha, rfl⟩
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`sUnion`](../../lean-minilib/Minilib/GenTopology.lean#L25)　集合族的聯集 `⋃₀ S`。
- [`TopSpace`](../../lean-minilib/Minilib/GenTopology.lean#L28)　**拓樸空間**。
- [`compact_of_closed_subset`](../../lean-minilib/Minilib/GenTopology.lean#L120)　**緊緻集的閉子集是緊緻**。
- [`closed_of_compact`](../../lean-minilib/Minilib/GenTopology.lean#L154)　**Hausdorff 空間中的緊緻集是閉集**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
