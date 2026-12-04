# 第 37 章　FiniteGroup：有限群的 Lagrange 定理

> [原始檔 Minilib/FiniteGroup.lean](../../lean-minilib/Minilib/FiniteGroup.lean)（127 行）
>
> 直接匯入 [GroupHom](./035-GroupHom.md)、[NumberTheory](./007-NumberTheory.md)。
>
> 本檔未新增公理。

## 本章重點

有限群中，子群的元素個數整除整個群的元素個數。

## Lean 定理

[`lagrange` 的原始宣告](../../lean-minilib/Minilib/FiniteGroup.lean#L84)

```lean
theorem lagrange {elems : List G} (he : IsEnum elems) {H : Set G} (hH : IsSubgroup H) :
    card elems H ∣ elems.length
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

用無重複且列出全部元素的串列計數。左乘可反轉，所以每一個左陪集，也就是把子群元素一起左乘固定元素所得的集合，都跟子群一樣大。逐次剝離陪集，把總數累積成子群大小的倍數。

[證明開頭節錄](../../lean-minilib/Minilib/FiniteGroup.lean#L85)

```lean
:= by
  -- `S` 是陪集的聯集 ⇒ `|H|` 整除 `|S|`（對 `|S|` 強歸納）
  have key : ∀ n (S : Set G), card elems S = n →
      (∀ x y, S x → inv x * y ∈ H → S y) → card elems H ∣ card elems S := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
```

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

## 同檔可接著讀的宣告

- [`IsEnum`](../../lean-minilib/Minilib/FiniteGroup.lean#L31)　`elems` 列舉了整個群：不重複、含所有元素。
- [`card`](../../lean-minilib/Minilib/FiniteGroup.lean#L34)　子集 `P` 的元素個數。
- [`card_translate`](../../lean-minilib/Minilib/FiniteGroup.lean#L44)　**平移不改變大小**：`|{x | P(a⁻¹x)}| = |P|`。
- [`card_coset`](../../lean-minilib/Minilib/FiniteGroup.lean#L57)　**每個陪集與 `H` 一樣大**。
- [`subgroup_of_prime`](../../lean-minilib/Minilib/FiniteGroup.lean#L121)　**質數階群的子群只有兩種**：`|H| = 1` 或 `|H| = p`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
