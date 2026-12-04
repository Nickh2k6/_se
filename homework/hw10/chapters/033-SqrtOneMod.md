# 第 33 章　SqrtOneMod：質數模下的平方根分類

> [原始檔 Minilib/SqrtOneMod.lean](../../lean-minilib/Minilib/SqrtOneMod.lean)（49 行）
>
> 直接匯入 [QuadResidue](./032-QuadResidue.md)。
>
> 本檔未新增公理。

## 本章重點

模質數 p 時，若 `x² ≡ 1`，則 x 與 1 或 −1 同餘。

## Lean 定理

[`sq_eq_one_mod` 的原始宣告](../../lean-minilib/Minilib/SqrtOneMod.lean#L20)

```lean
theorem sq_eq_one_mod {p x : Nat} (hp : Prime p) (h : x * x % p = 1) : x % p = 1 ∨ x % p = p - 1
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把差寫成 `(x − 1)(x + 1)`。p 整除乘積，再用質數整除乘積必整除某個因子的性質，把結論拆成兩種同餘情況。

[證明開頭節錄](../../lean-minilib/Minilib/SqrtOneMod.lean#L20)

```lean
:= by
  have hp2 := hp.left
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := by
    rcases x with _ | y
    · simp at h
    · exact ⟨y, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, (y + 1) * (y + 1) = p * q + 1 := ⟨(y + 1) * (y + 1) / p, by
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`pow_half_mod`](../../lean-minilib/Minilib/SqrtOneMod.lean#L40)　**`a^((p−1)/2) ≡ ±1 (mod p)`**（`p` 奇質數、`p ∤ a`）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
