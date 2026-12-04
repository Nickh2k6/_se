# 第 36 章　RingHom：環同態、理想與域上的單射

> [原始檔 Minilib/RingHom.lean](../../lean-minilib/Minilib/RingHom.lean)（139 行）
>
> 直接匯入 [Algebra](./003-Algebra.md)、[Set](./011-Set.md)。
>
> 本檔未新增公理。

## 本章重點

從域出發、保持 1 且目標滿足定理條件的環同態是單射。

## Lean 定理

[`field_hom_injective` 的原始宣告](../../lean-minilib/Minilib/RingHom.lean#L130)

```lean
theorem field_hom_injective {f : F → B} (hf : IsRingHom f) : Function.Injective f := by
  refine (injective_iff_ker hf).mpr fun a ha => ?_
  refine by_contra fun hne => (zero_ne_one : (0 : B) ≠ 1) ?_
  rw [← hf.right.right, ← Field.mul_inv_cancel a hne, hf.right.left, ha, zero_mul]
```

## 怎麼證明

先用 `injective_iff_ker` 將問題縮成核裡的元素必為零。假設 f(a)=0 且 a 非零，則 `a·inv a=1`。把同態套上去，左邊因 f(a)=0 變零，右邊因保 1 仍為 1，違反目標環的 `zero_ne_one`。同一檔另有把核視為理想的定理。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`IsRingHom`](../../lean-minilib/Minilib/RingHom.lean#L27)　環同態：保加法、乘法與 `1`。
- [`ker`](../../lean-minilib/Minilib/RingHom.lean#L52)　核：被送到 `0` 的元素。
- [`hom_zero`](../../lean-minilib/Minilib/RingHom.lean#L31)　**環同態保 `0`**。
- [`hom_neg`](../../lean-minilib/Minilib/RingHom.lean#L36)　**環同態保負元**：`f(−a) = −f(a)`。
- [`injective_iff_ker`](../../lean-minilib/Minilib/RingHom.lean#L55)　**環同態是單射 ⇔ 核只有 `0`**。
- [`ker_isIdeal`](../../lean-minilib/Minilib/RingHom.lean#L83)　**核是理想**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
