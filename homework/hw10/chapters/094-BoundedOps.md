# 第 94 章　BoundedOps：有界線性算子的完備性

> [原始檔 Minilib/BoundedOps.lean](../../lean-minilib/Minilib/BoundedOps.lean)（180 行）
>
> 直接匯入 [NormedSpace](./087-NormedSpace.md)。
>
> 本檔未新增公理。

## 本章重點

當值域完備時，在單位球上一致成為 Cauchy 的有界線性算子列有極限算子。

## Lean 定理

[`bl_complete` 的原始宣告](../../lean-minilib/Minilib/BoundedOps.lean#L87)

```lean
theorem bl_complete (hW : Complete W) {T : Nat → V → W} {C : Nat → Real} (hT : ∀ n, BoundedLinear (T n) (C n))
    (hcau : ∀ ε, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → ∀ v, norm (sub (T m v) (T n v)) ≤ ε * norm v) :
    ∃ S : V → W, ∃ D, BoundedLinear S D ∧ ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ v, norm (sub (T n v) (S v)) ≤ ε * norm v
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

固定 v，將一致 Cauchy 條件的誤差參數選成 `ε/(‖v‖+1)`，就知道 `Tₙ v` 是 Cauchy 數列。由值域完備性逐點選出極限 `S v`。讓兩個索引中的一個趨向無窮，把 `‖Tₘ v − Tₙ v‖` 的界傳到 `‖Tₙ v − S v‖`。最後用極限唯一性證明 S 保持相加與純量乘法，並以和某一個 Tₙ 的差控制 S 的範數。

[證明開頭節錄](../../lean-minilib/Minilib/BoundedOps.lean#L89)

```lean
:= by
  -- 逐點收斂
  have hpt : ∀ v, ∃ L, Tendsto (fun n => T n v) L := fun v => hW _ (fun ε hε => by
    have hv : 0 < norm v + 1 := by have := norm_nonneg v; grind
    obtain ⟨N, hN⟩ := hcau (ε * inv (norm v + 1)) (mul_pos hε (inv_pos hv))
    refine ⟨N, fun m n hm hn => lt_of_le_of_lt (hN m n hm hn v) ?_⟩
    have iv := mul_inv_cancel _ (fun e => hv.2 e.symm)
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`IsBound`](../../lean-minilib/Minilib/BoundedOps.lean#L124)　`C` 是 `T` 的界。
- [`opNorm`](../../lean-minilib/Minilib/BoundedOps.lean#L133)　**算子範數** `‖T‖ = inf{C ≥ 0 : ‖Tu‖ ≤ C‖u‖}`。
- [`bound_opNorm`](../../lean-minilib/Minilib/BoundedOps.lean#L144)　**`‖Tu‖ ≤ ‖T‖·‖u‖`**。
- [`opNorm_add`](../../lean-minilib/Minilib/BoundedOps.lean#L172)　**`‖S + T‖ ≤ ‖S‖ + ‖T‖`**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
