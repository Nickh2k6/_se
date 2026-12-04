# 第 55 章　Convex：導數遞增如何推出凸性

> [原始檔 Minilib/Convex.lean](../../lean-minilib/Minilib/Convex.lean)（88 行）
>
> 直接匯入 [RealAnalysis](./014-RealAnalysis.md)。
>
> 本檔未新增公理。

## 本章重點

導數在區間上遞增時，函式圖形位在任意兩點連線的下方。這稱為凸性。

## Lean 定理

[`convex_of_deriv_mono` 的原始宣告](../../lean-minilib/Minilib/Convex.lean#L39)

```lean
theorem convex_of_deriv_mono {f f' : Real → Real} {a b : Real} (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
    (hmono : ∀ u v, a < u → u ≤ v → v < b → f' u ≤ f' v) : ConvexOn f a b
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

取兩端中間的加權點，對它左邊和右邊的兩段各用一次均值定理。左段割線斜率不大於右段，清掉正分母並整理，得到中間點的函式值上界。

[證明開頭節錄](../../lean-minilib/Minilib/Convex.lean#L41)

```lean
:= by
  intro x y t hax hxy hyb ht0 ht1
  have h1t : 0 < 1 - t := sub_pos ht1
  have hD : 0 < y - x := sub_pos hxy
  have hxz : x < t * x + (1 - t) * y := lt_of_sub_pos (by have := mul_pos h1t hD; grind)
  have hzy : t * x + (1 - t) * y < y := lt_of_sub_pos (by have := mul_pos ht0 hD; grind)
  obtain ⟨c1, hxc1, hc1z, e1⟩ := mvt_between' hcont hdiff hax hxz (le_of_lt (lt_of_lt_of_le hzy hyb))
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`ConvexOn`](../../lean-minilib/Minilib/Convex.lean#L24)　在 `[a, b]` 上**凸**（兩點 Jensen 不等式）。
- [`convex_of_deriv2_nonneg`](../../lean-minilib/Minilib/Convex.lean#L61)　**二階導數非負 ⇒ 凸**：`f'' ≥ 0` 使 `f'` 遞增，再用 `convex_of_deriv_mono`。
- [`jensen_midpoint`](../../lean-minilib/Minilib/Convex.lean#L77)　**Jensen（中點形式）**：凸函數滿足 `f((x + y)/2) ≤ (f(x) + f(y))/2`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
