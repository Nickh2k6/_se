# 第 91 章　Contraction：實數上的壓縮映射

> [原始檔 Minilib/Contraction.lean](../../lean-minilib/Minilib/Contraction.lean)（134 行）
>
> 直接匯入 [Series](./018-Series.md)。
>
> 本檔未新增公理。

## 本章重點

實數函式若讓所有距離乘上一個小於 1 的固定比例上界，反覆代入會收斂到不動點。

## Lean 定理

[`contraction_fixed` 的原始宣告](../../lean-minilib/Minilib/Contraction.lean#L77)

```lean
theorem contraction_fixed (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hlip : ∀ x y, abs (f x - f y) ≤ k * abs (x - y)) (x0 : Real) :
    ∃ L, SeqTendsTo (iter f x0) L ∧ f L = L
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

相鄰迭代值之差以幾何速度縮小，有限幾何和再控制任兩個晚期值的差。實數完備性提供極限。壓縮條件保證可以把函式帶過極限，於是極限等於自己的像。

[證明開頭節錄](../../lean-minilib/Minilib/Contraction.lean#L79)

```lean
:= by
  let C := abs (iter f x0 1 - iter f x0 0) * inv (1 - k)
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (le_of_lt (inv_pos (sub_pos hk1)))
  -- `|uₙ₊ⱼ − uₙ| ≤ kⁿ·C`
  have hbound : ∀ n j, abs (iter f x0 (n + j) - iter f x0 n) ≤ npow k n * C := fun n j => by
    refine le_trans _ _ _ (iter_dist hk0 hlip x0 n j) ?_
    rw [show npow k n * C = npow k n * abs (iter f x0 1 - iter f x0 0) * inv (1 - k) from
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`iter`](../../lean-minilib/Minilib/Contraction.lean#L22)　迭代 `u₀ = x₀`、`uₙ₊₁ = f(uₙ)`。
- [`contraction_unique`](../../lean-minilib/Minilib/Contraction.lean#L123)　**壓縮映射定理（唯一性）**：不動點至多一個。
- [`npow_add`](../../lean-minilib/Minilib/Contraction.lean#L27)　`xᵐ⁺ⁿ = xᵐ·xⁿ`（實數）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
