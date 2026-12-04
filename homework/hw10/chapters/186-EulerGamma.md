# 第 186 章　EulerGamma：Euler–Mascheroni 常數的存在

> [原始檔 Minilib/EulerGamma.lean](../../lean-minilib/Minilib/EulerGamma.lean)（87 行）
>
> 直接匯入 [ExpIneq](./068-ExpIneq.md)。
>
> 本檔未新增公理。

## 本章重點

調和和減去 `log(n+1)` 的差收斂到 [0,1] 內的一個常數。

## Lean 定理

[`euler_gamma` 的原始宣告](../../lean-minilib/Minilib/EulerGamma.lean#L67)

```lean
theorem euler_gamma : ∃ γ, SeqTendsTo gammaSeq γ ∧ 0 ≤ γ ∧ γ ≤ 1
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

每次加一項時，用兩個相鄰倒數夾住 log 的增量。差因此具單調性，另一側的估計則提供固定界線。把它交給有界單調數列收斂定理即可取得一個實數極限。

[證明開頭節錄](../../lean-minilib/Minilib/EulerGamma.lean#L67)

```lean
:= by
  have hmono : ∀ n, gammaSeq n ≤ gammaSeq (n + 1) := fun n => by
    have b := log_succ_bounds (natCast_succ_pos n)
    show partialSum harm n - log (natCast n + 1)
      ≤ partialSum harm n + inv (natCast n + 1) - log (natCast n + 1 + 1)
    grind
  have hbd : ∀ n, gammaSeq n ≤ 1 := fun n => by
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`gammaSeq`](../../lean-minilib/Minilib/EulerGamma.lean#L64)　`γₙ = Hₙ − log(n + 1)`。
- [`harm_le_log`](../../lean-minilib/Minilib/EulerGamma.lean#L43)　`Hₙ = Σ_{k<n} 1/(k + 1)`；`Hₙ₊₁ − 1 ≤ log(n + 1)`。
- [`log_le_harm`](../../lean-minilib/Minilib/EulerGamma.lean#L55)　`log(n + 1) ≤ Hₙ`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
