# 第 110 章　MeasClosure：可測函式在加法與上確界下的封閉性

> [原始檔 Minilib/MeasClosure.lean](../../lean-minilib/Minilib/MeasClosure.lean)（175 行）
>
> 直接匯入 [LebesgueAdd](./109-LebesgueAdd.md)。
>
> 本檔未新增公理。

## 本章重點

兩個可測的實值函式相加仍可測。此處可測性以大於門檻的點所形成的集合來檢查。

## Lean 定理

[`meas_add` 的原始宣告](../../lean-minilib/Minilib/MeasClosure.lean#L65)

```lean
theorem meas_add {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g) : Measurable M (fun x => f x + g x) :=
  fun c => by
    have e : (fun x => c < f x + g x)
        = iUnion (fun n => iUnion (fun k => (fun x => qd n k < f x) ∩ (fun x => c - qd n k < g x))) := by
      apply Set.ext; intro x; constructor
      · intro hx
        have hx' : c < f x + g x := hx
        obtain ⟨n, k, h1, h2⟩ := dense_q (f x - (f x + g x - c)) (ε := f x + g x - c) (by grind)
        exact ⟨n, k, show qd n k < f x by grind, show c - qd n k < g x by grind⟩
      · rintro ⟨n, k, h1, h2⟩
        have a : qd n k < f x := h1; have b : c - qd n k < g x := h2
        show c < f x + g x; grind
    rw [e]
    exact M.iUnion_meas _ (fun n => M.iUnion_meas _ (fun k => M.inter_meas (hf _) (hg _)))
```

## 怎麼證明

用可數而稠密的二進格點 q，把 `f+g>c` 寫成許多 `f>q` 與 `g>c−q` 的交集之聯集。嚴格大於給出選 q 的空隙，可數聯集與交集都保可測。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`qd`](../../lean-minilib/Minilib/MeasClosure.lean#L28)　二進位格點 `k·2⁻ⁿ − n`。
- [`supSeq`](../../lean-minilib/Minilib/MeasClosure.lean#L145)　有上界數列的上確界。
- [`dense_q`](../../lean-minilib/Minilib/MeasClosure.lean#L40)　**格點稠密**。
- [`meas_sup`](../../lean-minilib/Minilib/MeasClosure.lean#L167)　**可數上確界可測**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
