# 第 201 章　Eigen：每個非空複方陣都有特徵值

> [原始檔 Minilib/Eigen.lean](../../lean-minilib/Minilib/Eigen.lean)（64 行）
>
> 直接匯入 [CharPoly](./051-CharPoly.md)、[FTA](./176-FTA.md)。
>
> 本檔未新增公理。

## 本章重點

非空複方陣有一個複數使相應的特徵矩陣行列式為零。

## Lean 定理

[`exists_eigenvalue` 的原始宣告](../../lean-minilib/Minilib/Eigen.lean#L38)

```lean
theorem exists_eigenvalue {n : Nat} (A : Mat (n + 1) Complex) :
    ∃ l : Complex, det (n + 1) (fun i j => (if i = j then l else 0) - A i j) = 0 := by
  have hmon := charPoly_monic (n + 1) A
  have h1 : charPoly A (n + 1) ≠ 0 := by rw [hmon]; exact fun h => zero_ne_one h.symm
  have hne : coeffs (charPoly A) (n + 1) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_coeffs] at this; simp at this
  obtain ⟨l, hl⟩ := Complex.fta h1 hne
  refine ⟨l, ?_⟩
  rw [← ev_charPoly, ← hl, Complex.eval_append_single, eval_coeffs, length_coeffs]
  show sumRange _ (n + 1) + _ * _ + charPoly A (n + 1 + 1) * npow l (n + 1 + 1) = _
  rw [degLe_charPoly A (n + 1 + 1) (by omega)]
  show _ = sumRange _ (n + 1) + charPoly A (n + 1) * npow l (n + 1)
  grind
```

## 怎麼證明

將特徵多項式的有限段係數收進串列，證明串列求值與形式冪級數的截斷求值一致。首一性保證對非空矩陣所得多項式具有正次數，於是代數基本定理給根。用特徵多項式的代值公式換成行列式條件。

把 `det(λI−A)=0` 當成特徵值的判準，需要先把行列式看成 λ 的多項式。程式沿用第 51 章已證的兩件事。多項式的最高次係數是 1，而且在 λ 代值等於 `det(λI−A)`。前者可以交給代數基本定理找根，後者確保找到的根能回到矩陣問題。

## 這段 Lean 語法怎麼讀

`Mat (n + 1) Complex` 在型別上保證維度至少為 1。`fun i j => …` 逐格建特徵矩陣，`if i = j then l else 0` 給出對角矩陣 λI 的元素。最後用存在命題 `∃ l` 同時交出 l 和行列式等於零的證明。

## 同檔可接著讀的宣告

- [`coeffs`](../../lean-minilib/Minilib/Eigen.lean#L24)　前 `n` 個係數組成的多項式串列。
- [`eigMat`](../../lean-minilib/Minilib/Eigen.lean#L53)　`λI − A`。
- [`eval_coeffs`](../../lean-minilib/Minilib/Eigen.lean#L30)　其值就是截斷求值。
- [`not_invertible_eigen`](../../lean-minilib/Minilib/Eigen.lean#L57)　推論：在特徵值 `λ` 處 `λI − A` 沒有反矩陣。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
