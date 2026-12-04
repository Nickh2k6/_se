# 第 57 章　Integral：以 Riemann 和建立積分

> [原始檔 Minilib/Integral.lean](../../lean-minilib/Minilib/Integral.lean)（572 行）
>
> 直接匯入 [RealAnalysis](./014-RealAnalysis.md)、[Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

對連續函式，切得夠細的分割，其左端點 Riemann 和接近定義好的積分。

## Lean 定理

[`integral_approx` 的原始宣告](../../lean-minilib/Minilib/Integral.lean#L478)

```lean
theorem integral_approx {f : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    {ε : Real} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ ps : List Real,
    List.Pairwise (· ≤ ·) (a :: ps) → Fine δ a ps → lastPt a ps = b →
    abs (rsum f a ps - integral f a b) ≤ (ε + ε) * (b - a) := by
  obtain ⟨δ, hδ, hclose⟩ := close_of_cont hab hf hε
  obtain ⟨N, hN⟩ := step_small a b hδ
  refine ⟨δ, hδ, fun ps hp hpf hpl => ?_⟩
  have hlim := seq_add (seq_const (rsum f a ps)) (seq_neg (seq_shift' N (R_tendsTo hab hf)))
  refine abs_le_of_tendsTo hlim (fun n => ?_)
  exact hclose ps _ hp (unif_sorted' hab (n + N)) hpf
    (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN (n + N) (Nat.le_add_left N n))) a _) hpl
    (unif_last a b _)
```

## 怎麼證明

用一致連續控制短區間內的函式值差，再乘以區間長度並累加。透過分割細化比較不同分割的和，得到極限，再把近似誤差的界推回到一般夠細的分割。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`rsum`](../../lean-minilib/Minilib/Integral.lean#L33)　左端點 Riemann 和：從 `a` 出發依序走過 `ps`。
- [`lastPt`](../../lean-minilib/Minilib/Integral.lean#L38)　分割的終點。
- [`rsum_local`](../../lean-minilib/Minilib/Integral.lean#L79)　**局部估計**：分割點上 `|f − c| ≤ ε` ⇒ `|S − c·(b − a)| ≤ ε·(b − a)`。
- [`rsum_refine`](../../lean-minilib/Minilib/Integral.lean#L103)　**加細估計**：`f` 在 `[lo, hi]` 上「距離 `< δ` ⇒ 函數值差 `≤ ε`」，`ps` 每段 `< δ`， 遞增串列 `zs` 含 `ps` 的所有點、終點相同 ⇒ `|S(zs) − S(ps)| ≤ ε·(b − a)`。
- [`rsum_close`](../../lean-minilib/Minilib/Integral.lean#L207)　**兩個細分割的 Riemann 和很接近**：`ps`、`qs` 都是 `[a, b]` 上每段 `< δ` 的分割 ⇒ `|S(ps) − S(qs)| ≤ 2ε·(b − a)`。共同加細取 `mergeSort (ps ++ qs)`。
- [`R_cauchy`](../../lean-minilib/Minilib/Integral.lean#L414)　**連續 ⇒ 等分 Riemann 和收斂**（Cauchy 判準）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
