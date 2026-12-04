# 第 183 章　WeightedAMGM：加權算術與幾何平均

> [原始檔 Minilib/WeightedAMGM.lean](../../lean-minilib/Minilib/WeightedAMGM.lean)（48 行）
>
> 直接匯入 [ExpIneq](./068-ExpIneq.md)、[JensenN](./079-JensenN.md)。
>
> 本檔未新增公理。

## 本章重點

正數的加權幾何平均不超過加權算術平均，權重為正且總和為 1。

## Lean 定理

[`weighted_am_gm` 的原始宣告](../../lean-minilib/Minilib/WeightedAMGM.lean#L23)

```lean
theorem weighted_am_gm {a w : Nat → Real} (ha : ∀ k, 0 < a k) (hw : ∀ k, 0 < w k) (n : Nat)
    (h1 : partialSum w (n + 1) = 1) :
    exp (partialSum (fun k => w k * log (a k)) (n + 1)) ≤ partialSum (fun k => w k * a k) (n + 1)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

先記加權算術平均為 A，按 `aₖ/A` 正規化。將每項套 `log y ≤ y−1`，加權後右邊總和等於零。把對數移回原尺度，再利用 exp 保序得到結論。

[證明開頭節錄](../../lean-minilib/Minilib/WeightedAMGM.lean#L25)

```lean
:= by
  obtain ⟨A, hA⟩ : ∃ A, A = partialSum (fun k => w k * a k) (n + 1) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact partialSum_pos (fun k => mul_pos (hw k) (ha k)) n
  have iA : A * inv A = 1 := mul_inv_cancel A (fun e => hA0.2 e.symm)
  -- 逐項：`wₖ log aₖ ≤ wₖ (log A + aₖ/A − 1)`
  have hterm : ∀ k, w k * log (a k) ≤ w k * log A + inv A * (w k * a k) - w k := fun k => by
    have hy : 0 < a k * inv A := mul_pos (ha k) (inv_pos hA0)
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
