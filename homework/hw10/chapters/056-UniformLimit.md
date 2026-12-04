# 第 56 章　UniformLimit：一致收斂保存連續性

> [原始檔 Minilib/UniformLimit.lean](../../lean-minilib/Minilib/UniformLimit.lean)（59 行）
>
> 直接匯入 [Limits](./013-Limits.md)。
>
> 本檔未新增公理。

## 本章重點

連續函式列的一致極限在同一點連續。一致的意思是同一個 N 對所有輸入點都有效。

## Lean 定理

[`continuousAt_of_unif` 的原始宣告](../../lean-minilib/Minilib/UniformLimit.lean#L29)

```lean
theorem continuousAt_of_unif {Fn : Nat → F → F} {f : F → F} {x : F} (hU : UnifConv Fn f)
    (hc : ∀ n, ContinuousAt (Fn n) x) : ContinuousAt f x
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把極限函式在兩點的差拆成三段，兩頭是極限和同一個近似函式的差，中間是近似函式在兩點之差。先固定夠大的 N，再用那一項的連續性，把三段各壓到 ε/3。

[證明開頭節錄](../../lean-minilib/Minilib/UniformLimit.lean#L30)

```lean
:= by
  intro ε hε
  obtain ⟨e, he⟩ : ∃ e : F, e = ε * inv (1 + 1 + 1) := ⟨_, rfl⟩
  have h3 : (0 : F) < 1 + 1 + 1 := by grind
  have i3 : (1 + 1 + 1) * inv (1 + 1 + 1 : F) = 1 := mul_inv_cancel _ (fun e => h3.2 e.symm)
  have he0 : 0 < e := by rw [he]; exact mul_pos hε (inv_pos h3)
  have h3e : e + e + e = ε := by rw [he]; grind
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`UnifConv`](../../lean-minilib/Minilib/UniformLimit.lean#L25)　`Fₙ → f` 一致收斂（在整個定義域上）。
- [`continuousOn_of_unif`](../../lean-minilib/Minilib/UniformLimit.lean#L53)　區間版：每個 `Fₙ` 在 `[a, b]` 上連續 ⇒ `f` 也是。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
