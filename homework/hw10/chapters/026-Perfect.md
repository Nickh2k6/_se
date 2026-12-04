# 第 26 章　Perfect：由 Mersenne 質數構造完全數

> [原始檔 Minilib/Perfect.lean](../../lean-minilib/Minilib/Perfect.lean)（153 行）
>
> 直接匯入 [Mersenne](./025-Mersenne.md)。
>
> 本檔未新增公理。

## 本章重點

若 q 是形如 `2^(k+1) − 1` 的質數，則 `2^k·q` 的正因數總和等於它的兩倍。

## Lean 定理

[`euclid_perfect` 的原始宣告](../../lean-minilib/Minilib/Perfect.lean#L135)

```lean
theorem euclid_perfect {k : Nat} (hq : Prime (2 ^ (k + 1) - 1)) :
    sigma (2 ^ k * (2 ^ (k + 1) - 1)) = 2 * (2 ^ k * (2 ^ (k + 1) - 1)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
  have h := sigma_two_pow_mul (k := k) hq hodd
  rw [show 1 + (2 ^ (k + 1) - 1) = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega] at h
  rw [Nat.pow_succ] at h ⊢
  generalize 2 ^ k = x at *
  have hx : x * 2 - 1 + 1 = x * 2 := by omega
  -- `σ + 2x = 2x·2x`，`N = x(2x − 1)`
  obtain ⟨y, hy⟩ : ∃ y, x * 2 - 1 = y := ⟨_, rfl⟩
  rw [hy] at h ⊢
  have : x * 2 = y + 1 := by omega
  rw [this] at h
  grind
```

## 怎麼證明

把因數分成 `2^i` 與 `q·2^i` 兩族，每族的 i 都介於 0 與 k。先證明分類沒有遺漏或重複，再把兩族的和化成等比和，代回 q 的值。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`divisors`](../../lean-minilib/Minilib/Perfect.lean#L23)　`n` 的所有因數（`n ≥ 1` 時）。
- [`sigma`](../../lean-minilib/Minilib/Perfect.lean#L26)　**因數和** `σ(n)`。
- [`sigma_two_pow_mul`](../../lean-minilib/Minilib/Perfect.lean#L124)　**`σ(2ᵏq) + (1 + q) = 2ᵏ⁺¹(1 + q)`**，即 `σ(2ᵏq) = (2ᵏ⁺¹ − 1)(1 + q)`（`q` 奇質數）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
