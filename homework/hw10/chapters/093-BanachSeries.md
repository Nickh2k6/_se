# 第 93 章　BanachSeries：完備空間中絕對收斂的級數

> [原始檔 Minilib/BanachSeries.lean](../../lean-minilib/Minilib/BanachSeries.lean)（65 行）
>
> 直接匯入 [BanachFixed](./092-BanachFixed.md)。
>
> 本檔未新增公理。

## 本章重點

向量項的範數級數有和時，完備賦範空間中的向量部分和會收斂。

## Lean 定理

[`abs_convergent` 的原始宣告](../../lean-minilib/Minilib/BanachSeries.lean#L45)

```lean
theorem abs_convergent (hC : Complete V) {u : Nat → V} {S : Real} (hS : HasSum (fun i => norm (u i)) S) :
    ∃ L, Tendsto (vsum u) L := by
  apply hC
  intro ε hε
  obtain ⟨N, hN⟩ := cauchy_of_tendsTo hS ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  have key : ∀ a j, N ≤ a → norm (sub (vsum u (a + j)) (vsum u a)) < ε := fun a j ha => by
    have h1 := norm_vsum_tail u a j
    have h2 := hN (a + j) a (by omega) ha
    have h3 := le_abs_self (partialSum (fun i => norm (u i)) (a + j) - partialSum (fun i => norm (u i)) a)
    grind
  rcases Nat.le_total n m with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩; exact key n j hn
  · obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
    rw [norm_sub_comm]; exact key m j hm
```

## 怎麼證明

用三角不等式把向量部分和尾段的範數，壓在對應的純量範數尾和下。純量級數收斂讓尾和趨零，所以向量部分和是 Cauchy 數列。完備性把這個條件轉成實際存在的極限。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`vsum`](../../lean-minilib/Minilib/BanachSeries.lean#L25)　部分和 `u₀ + ⋯ + uₙ₋₁`。
- [`norm_vsum_tail`](../../lean-minilib/Minilib/BanachSeries.lean#L33)　`‖Σ_{n≤i<n+j} uᵢ‖ ≤ Σ_{n≤i<n+j} ‖uᵢ‖`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
