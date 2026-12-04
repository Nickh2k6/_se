# 第 101 章　EIrrational：用階乘證明 e 是無理數

> [原始檔 Minilib/EIrrational.lean](../../lean-minilib/Minilib/EIrrational.lean)（142 行）
>
> 直接匯入 [Series](./018-Series.md)、[NumberTheory](./007-NumberTheory.md)。
>
> 本檔未新增公理。

## 本章重點

e 無法寫成自然數 p 與正自然數 q 的比例。Lean 把等式去掉分母，寫成 `q·e ≠ p`。

## Lean 定理

[`e_irrational` 的原始宣告](../../lean-minilib/Minilib/EIrrational.lean#L116)

```lean
theorem e_irrational (p q : Nat) (hq : 0 < q) : natCast q * e ≠ natCast p
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

若 e 有自然數分母，可用一個夠大的階乘把分母消去。把 e 的級數分成有限段和尾段。乘上階乘後，前段是整數，尾段則由階乘的成長控制在 0 和 1 之間，因此總值不可能是整數。

[證明開頭節錄](../../lean-minilib/Minilib/EIrrational.lean#L116)

```lean
:= by
  intro he
  obtain ⟨N, hN⟩ : ∃ N, N = q + 2 := ⟨_, rfl⟩
  -- `N!·e = (N!/q)·p` 是自然數
  obtain ⟨c, hc⟩ := (show q ∣ fact N from Nat.dvd_trans (dvd_fact hq (by omega)) (Nat.dvd_refl _))
  have hA : natCast (fact N) * e = natCast (c * p) := by
    rw [hc, natCast_mul, natCast_mul, ← he]; grind
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`e`](../../lean-minilib/Minilib/EIrrational.lean#L24)　`e = exp 1`。
- [`tail_bounds`](../../lean-minilib/Minilib/EIrrational.lean#L86)　**尾項估計**：`t_{N+1} ≤ e − Σ_{k ≤ N} 1/k! ≤ 2 t_{N+1}`。
- [`fact_mul_expTerm`](../../lean-minilib/Minilib/EIrrational.lean#L36)　`n! · (1/n!) = 1`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
