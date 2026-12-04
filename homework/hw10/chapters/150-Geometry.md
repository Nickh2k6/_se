# 第 150 章　Geometry：座標幾何與三角形外心

> [原始檔 Minilib/Geometry.lean](../../lean-minilib/Minilib/Geometry.lean)（437 行）
>
> 直接匯入 [Sqrt](./015-Sqrt.md)、[Matrix](./045-Matrix.md)。
>
> 本檔未新增公理。

## 本章重點

非退化三角形存在距三個頂點等遠的外心。

## Lean 定理

[`circumcenter_exists` 的原始宣告](../../lean-minilib/Minilib/Geometry.lean#L419)

```lean
theorem circumcenter_exists (A B C : Point) (h : ¬ collinear A B C) :
    ∃ O : Point, distSq O A = distSq O B ∧ distSq O A = distSq O C := by
  -- 以 `u = B − A`、`v = C − A` 解 `u·Q = |u|²`、`v·Q = |v|²`（Cramer），取 `O = A + Q/2`
  have hD : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 := h
  obtain ⟨h1, h2⟩ := Matrix.cramer2 (B.1 - A.1) (B.2 - A.2) (C.1 - A.1) (C.2 - A.2)
    (sq (B.1 - A.1) + sq (B.2 - A.2)) (sq (C.1 - A.1) + sq (C.2 - A.2)) hD
  generalize (sq (B.1 - A.1) + sq (B.2 - A.2)) * (C.2 - A.2)
    - (B.2 - A.2) * (sq (C.1 - A.1) + sq (C.2 - A.2)) = X at h1 h2
  generalize inv ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = k at h1 h2
  generalize (B.1 - A.1) * (sq (C.1 - A.1) + sq (C.2 - A.2))
    - (sq (B.1 - A.1) + sq (B.2 - A.2)) * (C.1 - A.1) = Y at h1 h2
  have hc : inv (2 : Real) + inv (2 : Real) = 1 := inv_natCast_pair
  refine ⟨(A.1 + inv 2 * (X * k), A.2 + inv 2 * (Y * k)), ?_, ?_⟩
  · exact equidist_of_dot A B _ _ (by grind)
  · exact equidist_of_dot A C _ _ (by grind)
```

## 怎麼證明

把等距式平方展開，未知點的平方項在相減時抵消。剩下兩條線性方程，係數由頂點差構成。非退化條件使行列式非零，可以構造解，再把兩條方程換回等距。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`Point`](../../lean-minilib/Minilib/Geometry.lean#L20)　平面上的點。
- [`distSq`](../../lean-minilib/Minilib/Geometry.lean#L27)　兩點距離的平方。
- [`law_of_cosines`](../../lean-minilib/Minilib/Geometry.lean#L246)　**餘弦定理（向量形式）**：`|p − r|² = |p − q|² + |r − q|² − 2 (p − q)·(r − q)`。 `(p − q)·(r − q) = 0` 時就是畢氏定理。
- [`pythagoras_converse`](../../lean-minilib/Minilib/Geometry.lean#L255)　**逆畢氏定理**：距離平方相加則兩向量垂直。
- [`apollonius`](../../lean-minilib/Minilib/Geometry.lean#L348)　**中線長公式（Apollonius）**：`M` 是 `AB` 的中點 ⇒ `|PA|² + |PB|² = 2|PM|² + 2|AM|²`。
- [`dist_triangle`](../../lean-minilib/Minilib/Geometry.lean#L383)　**三角不等式**：`dist p r ≤ dist p q + dist q r`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
