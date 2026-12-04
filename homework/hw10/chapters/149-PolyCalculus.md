# 第 149 章　PolyCalculus：多項式微分及奇次多項式有根

> [原始檔 Minilib/PolyCalculus.lean](../../lean-minilib/Minilib/PolyCalculus.lean)（198 行）
>
> 直接匯入 [Polynomial](./039-Polynomial.md)、[RealAnalysis](./014-RealAnalysis.md)。
>
> 本檔未新增公理。

## 本章重點

符合奇次與首項條件的實係數多項式有實根。

## Lean 定理

[`odd_degree_root` 的原始宣告](../../lean-minilib/Minilib/PolyCalculus.lean#L183)

```lean
theorem odd_degree_root (q : List Real) {k : Real} (hk : k ≠ 0)
    (hodd : q.length % 2 = 1) : ∃ x, eval (q ++ [k]) x = 0 := by
  cases le_total 0 k with
  | inl h => exact odd_degree_root_pos q ⟨h, Ne.symm hk⟩ hodd
  | inr h =>
    have hk' : 0 < -1 * k := by
      rw [neg_mul, one_mul]; exact neg_pos_of_neg ⟨h, hk⟩
    obtain ⟨x, hx⟩ := odd_degree_root_pos (smul (-1) q) hk'
      (by rw [length_smul]; exact hodd)
    refine ⟨x, ?_⟩
    rw [← smul_append, eval_smul, neg_mul, one_mul] at hx
    rw [← neg_neg (eval (q ++ [k]) x), hx, neg_zero]
```

## 怎麼證明

用係數串列的遞迴表示控制遠離原點的求值，最高次項最後決定符號。奇次時正負兩端的符號相反，而多項式可由常數、乘法及加法的封閉性證出連續，因此可套中間值定理。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`derivPoly`](../../lean-minilib/Minilib/PolyCalculus.lean#L40)　形式導數：`(c + x·q)' = q + x·q'`。
- [`PosAtTop`](../../lean-minilib/Minilib/PolyCalculus.lean#L77)　`x → +∞` 時最終 `≥` 某正數。
- [`continuousAt_eval`](../../lean-minilib/Minilib/PolyCalculus.lean#L32)　**多項式處處連續**。
- [`deriv_eval`](../../lean-minilib/Minilib/PolyCalculus.lean#L45)　**多項式可微**，導數就是形式導數的值。
- [`pos_atTop`](../../lean-minilib/Minilib/PolyCalculus.lean#L135)　**首項係數為正 ⇒ `x → +∞` 時最終為正**。
- [`atBot_parity`](../../lean-minilib/Minilib/PolyCalculus.lean#L142)　**`x → −∞` 時的符號由次數奇偶決定**（首項係數為正）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
