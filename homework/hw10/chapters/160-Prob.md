# 第 160 章　Prob：抽象機率空間與 Bayes 公式

> [原始檔 Minilib/Prob.lean](../../lean-minilib/Minilib/Prob.lean)（243 行）
>
> 直接匯入 [Set](./011-Set.md)、[Real](./012-Real.md)。
>
> 本檔未新增公理。

## 本章重點

條件機率可由反方向的條件機率和原事件機率換算。程式把兩個分母的條件寫成 `P s ≠ 0` 與 `P t ≠ 0`。

## Lean 定理

[`bayes` 的原始宣告](../../lean-minilib/Minilib/Prob.lean#L131)

```lean
theorem bayes (s t : Set Ω) (hs : P s ≠ 0) (ht : P t ≠ 0) :
    p_cond s t ht = p_cond t s hs * P s / P t := by
  show P (s ∩ t) * inv (P t) = (P (t ∩ s) * inv (P s)) * P s * inv (P t)
  rw [inter_comm s t, Ring.mul_assoc (P (t ∩ s)) (inv (P s)) (P s),
    inv_mul_cancel (P s) hs, Ring.mul_one]
```

## 怎麼證明

條件機率由交集機率除以條件事件機率定義。把 `P(A∩B)` 分別寫成兩個條件機率乘其分母，利用交集交換律對齊，再以非零證明合法地消去分母。

## 這段 Lean 語法怎麼讀

`show` 把目標寫成展開後較容易對照的式子，Lean 會檢查新舊目標在定義上相同。`fun x => …` 建立一個接收 x 的函式，也能用於給出「對任意 x」的證明。

## 同檔可接著讀的宣告

- [`Set.Disjoint`](../../lean-minilib/Minilib/Prob.lean#L26)　兩集合不相交。
- [`ProbSpace`](../../lean-minilib/Minilib/Prob.lean#L29)　有限可加機率空間。
- [`p_union_le`](../../lean-minilib/Minilib/Prob.lean#L89)　**Boole 不等式（聯集上界）**：`P(s ∪ t) ≤ P s + P t`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
