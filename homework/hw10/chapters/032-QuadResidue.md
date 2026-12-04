# 第 32 章　QuadResidue：負一的平方根與四除餘一的質數

> [原始檔 Minilib/QuadResidue.lean](../../lean-minilib/Minilib/QuadResidue.lean)（97 行）
>
> 直接匯入 [TwoSquares](./031-TwoSquares.md)。
>
> 本檔未新增公理。

## 本章重點

奇質數 p 下，某個整數的平方與 −1 同餘，恰好發生在 p 除以 4 餘 1 時。

## Lean 定理

[`neg_one_sq_iff` 的原始宣告](../../lean-minilib/Minilib/QuadResidue.lean#L68)

```lean
theorem neg_one_sq_iff {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    (∃ x, p ∣ x * x + 1) ↔ p % 4 = 1 := by
  refine ⟨fun ⟨x, hx⟩ => mod_four_of_dvd_sq_add_one hp h2 hx, fun h4 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  refine ⟨fact (2 * m), Int.natCast_dvd_natCast.mp ?_⟩
  have := sq_eq_neg_one hp
  push_cast; exact this
```

## 怎麼證明

從 `x² ≡ −1` 出發，若 p 除以 4 餘 3，則 `x^(p−1)` 按成對的平方計算會是 −1，按費馬小定理卻必須是 1。反方向使用二平方和章準備的 Wilson 定理推論。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`mod_four_of_dvd_sq_add_one`](../../lean-minilib/Minilib/QuadResidue.lean#L44)　**奇質數 `p ∣ x² + 1` ⇒ `p ≡ 1 (mod 4)`**。
- [`exists_prime_mod_four_one`](../../lean-minilib/Minilib/QuadResidue.lean#L77)　**`4k + 1` 型質數有無限多個**。
- [`pow_pred_mod`](../../lean-minilib/Minilib/QuadResidue.lean#L22)　`(p − 1)ᵐ mod p`：偶次為 1，奇次為 `p − 1`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
