# 第 38 章　GroupOrder：有限群中元素的階

> [原始檔 Minilib/GroupOrder.lean](../../lean-minilib/Minilib/GroupOrder.lean)（135 行）
>
> 直接匯入 [FiniteGroup](./037-FiniteGroup.md)、[Finite](./030-Finite.md)。
>
> 本檔未新增公理。

## 本章重點

有限群的元素有最小正指數 d 使 `a^d = 1`。這個 d 叫元素的階。

## Lean 定理

[`exists_order` 的原始宣告](../../lean-minilib/Minilib/GroupOrder.lean#L70)

```lean
theorem exists_order {elems : List G} (he : IsEnum elems) (a : G) :
    ∃ d, 0 < d ∧ npow a d = one ∧ ∀ k, 0 < k → k < d → npow a k ≠ one := by
  obtain ⟨k, hk, hak⟩ := exists_pow_eq_one he a
  obtain ⟨d, ⟨hd, had⟩, hmin⟩ := exists_least (P := fun k => 0 < k ∧ npow a k = one) k ⟨hk, hak⟩
  exact ⟨d, hd, had, fun k h1 h2 h3 => hmin k h2 ⟨h1, h3⟩⟩
```

## 怎麼證明

從 `a^0` 到 `a^n` 共 n+1 項，只有 n 個群元素可用，鴿籠原理給出兩項相等。用群消去律得到一個正指數，再用自然數良序取得最小者。後續用餘數描述所有冪，並得出元素階與群大小的關係。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`powers`](../../lean-minilib/Minilib/GroupOrder.lean#L81)　`{aᵏ | k < d}`。
- [`exists_pow_eq_one`](../../lean-minilib/Minilib/GroupOrder.lean#L53)　**有正的 `k` 使 `aᵏ = 1`**（鴿籠原理）。
- [`pow_card_eq_one`](../../lean-minilib/Minilib/GroupOrder.lean#L111)　**`a^|G| = 1`**：階 `d` 整除 `|G|`（Lagrange）。
- [`cyclic_of_prime`](../../lean-minilib/Minilib/GroupOrder.lean#L119)　**質數階群是循環群**：`a ≠ 1` ⇒ 每個元素都是 `a` 的冪。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
