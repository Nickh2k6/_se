# 第 92 章　BanachFixed：Banach 空間上的不動點

> [原始檔 Minilib/BanachFixed.lean](../../lean-minilib/Minilib/BanachFixed.lean)（136 行）
>
> 直接匯入 [NormedSpace](./087-NormedSpace.md)、[Contraction](./091-Contraction.md)。
>
> 本檔未新增公理。

## 本章重點

完備賦範空間上的壓縮映射有唯一不動點，反覆迭代會收斂到它。

## Lean 定理

[`banach_fixed_point` 的原始宣告](../../lean-minilib/Minilib/BanachFixed.lean#L69)

```lean
theorem banach_fixed_point (hC : Complete V) (hT : ∀ u v, norm (sub (T u) (T v)) ≤ k * norm (sub u v))
    (hk0 : 0 ≤ k) (hk1 : k < 1) (x0 : V) :
    ∃ x, T x = x ∧ (∀ y, T y = y → y = x) ∧ Tendsto (iter T x0) x
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

對迭代步數歸納得相鄰距離的幾何上界，使用範數三角不等式推成整段距離界。完備性給出極限，壓縮條件將它送回自己。兩個不動點間距若大於零，就不能同時小於等於自身乘上小於 1 的數。

[證明開頭節錄](../../lean-minilib/Minilib/BanachFixed.lean#L71)

```lean
:= by
  obtain ⟨D, hD⟩ : ∃ D, D = norm (sub (iter T x0 1) x0) * inv (1 - k) := ⟨_, rfl⟩
  have hk1' : 0 < 1 - k := by grind
  have hD0 : 0 ≤ D := by rw [hD]; exact mul_nonneg (norm_nonneg _) (le_of_lt (inv_pos hk1'))
  -- `‖x_{n+j} − xₙ‖ ≤ kⁿ D`
  have hfar : ∀ n j, norm (sub (iter T x0 (n + j)) (iter T x0 n)) ≤ npow k n * D := fun n j => by
    have h1 := dist_far hT hk0 hk1 x0 n j
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`iter`](../../lean-minilib/Minilib/BanachFixed.lean#L27)　迭代 `Tⁿ x₀`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
