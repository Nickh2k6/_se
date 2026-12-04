# 第 25 章　Mersenne：Mersenne 與 Fermat 質數的必要條件

> [原始檔 Minilib/Mersenne.lean](../../lean-minilib/Minilib/Mersenne.lean)（85 行）
>
> 直接匯入 [NumberTheory](./007-NumberTheory.md)。
>
> 本檔未新增公理。

## 本章重點

若 `2^n − 1` 是質數，則 n 也是質數。

## Lean 定理

[`prime_of_mersenne` 的原始宣告](../../lean-minilib/Minilib/Mersenne.lean#L33)

```lean
theorem prime_of_mersenne {n : Nat} (hp : Prime (2 ^ n - 1)) : Prime n
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

取 n 的任意因數 d，將 n 寫作 `d·e`。`sub_one_dvd_pow_sub_one` 使 `2^d−1` 整除 `2^n−1`。後者是質數，因此前者只能是 1 或 `2^n−1`。靠 `2^d` 對指數的單射性，兩種情況分別給出 d=1 或 d=n。

[證明開頭節錄](../../lean-minilib/Minilib/Mersenne.lean#L33)

```lean
:= by
  have h2 := hp.left
  have hn : 2 ≤ n := by
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with e | e | e
    · subst e; simp at h2
    · subst e; simp at h2
    · exact e
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`fermat_prime_odd_factor`](../../lean-minilib/Minilib/Mersenne.lean#L66)　**`n ≥ 1`、`2ⁿ + 1` 是質數 ⇒ `n` 沒有大於 1 的奇因數**（`n` 是 2 的冪）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
