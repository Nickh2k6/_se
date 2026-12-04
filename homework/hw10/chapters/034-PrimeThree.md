# 第 34 章　PrimeThree：四除餘三的質數有無限多個

> [原始檔 Minilib/PrimeThree.lean](../../lean-minilib/Minilib/PrimeThree.lean)（58 行）
>
> 直接匯入 [QuadResidue](./032-QuadResidue.md)。
>
> 本檔未新增公理。

## 本章重點

對任意自然數界線 n，存在大於它且除以 4 餘 3 的質數。

## Lean 定理

[`exists_prime_mod_four_three` 的原始宣告](../../lean-minilib/Minilib/PrimeThree.lean#L35)

```lean
theorem exists_prime_mod_four_three (n : Nat) : ∃ p, n < p ∧ Prime p ∧ p % 4 = 3
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

考慮 `4·n! − 1`。它是奇數，若全部質因數都除以 4 餘 1，乘起來也會餘 1，因此必有一個餘 3 的質因數。任何不大於 n 的質數都整除 n!，不能同時整除這個少 1 的數。

[證明開頭節錄](../../lean-minilib/Minilib/PrimeThree.lean#L35)

```lean
:= by
  have hf := fact_pos n
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * fact n - 1 := ⟨_, rfl⟩
  have hN4 : N % 4 = 3 := by omega
  -- 若所有質因數都是 `4k + 1` 型則 `N ≡ 1`，矛盾
  obtain ⟨p, hp, hpd, hp3⟩ : ∃ p, Prime p ∧ p ∣ N ∧ p % 4 = 3 := by
    refine by_contra fun hno => ?_
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`mod_four_of_factors`](../../lean-minilib/Minilib/PrimeThree.lean#L19)　質因數全是 `4k + 1` 型 ⇒ 本身是 `4k + 1` 型。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
