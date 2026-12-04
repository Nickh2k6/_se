# 第 187 章　LogBounds：對數比值的三次誤差

> [原始檔 Minilib/LogBounds.lean](../../lean-minilib/Minilib/LogBounds.lean)（101 行）
>
> 直接匯入 [ExpIneq](./068-ExpIneq.md)。
>
> 本檔未新增公理。

## 本章重點

t 在 0 和 1/2 之間時，`log(1+t) − log(1−t)` 落在 `2t` 和 `2t+t³` 之間。

## Lean 定理

[`logRatio_bounds` 的原始宣告](../../lean-minilib/Minilib/LogBounds.lean#L51)

```lean
theorem logRatio_bounds {t : Real} (h0 : 0 ≤ t) (h1 : t + t ≤ 1) :
    t + t ≤ logRatio t ∧ logRatio t ≤ t + t + t * t * t
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

求導後把 log 比值的導數寫成 `2/(1−t²)`。對原式減去上下界，分別檢查導數符號，並用 t=0 時相等，把符號經由均值定理延伸到整段。

[證明開頭節錄](../../lean-minilib/Minilib/LogBounds.lean#L52)

```lean
:= by
  have hd : ∀ s, 0 < s → s < t → HasDerivAt logRatio s (inv (1 + s) + inv (1 - s)) :=
    fun s hs1 hs2 => deriv_logRatio (by grind) (by grind)
  have hc : ∀ s, 0 ≤ s → s ≤ t → ContinuousAt logRatio s :=
    fun s hs1 hs2 => continuousAt_of_deriv (deriv_logRatio (by grind) (by grind))
  constructor
  · have := monotone_of_deriv_nonneg (f := fun s => logRatio s - (s + s))
```

## 這段 Lean 語法怎麼讀

`constructor` 把可由兩個部件組成的命題拆開。若目標是 `A ↔ B`，兩個目標是正反方向。若目標是 `A ∧ B`，則分別證明 A 與 B。

## 同檔可接著讀的宣告

- [`logRatio`](../../lean-minilib/Minilib/LogBounds.lean#L22)　`L(t) = log(1 + t) − log(1 − t)`。
- [`uv_facts`](../../lean-minilib/Minilib/LogBounds.lean#L38)　`u = 1/(1+t)`、`v = 1/(1−t)` 時 `u + v = 2uv`、`uv(1 − t²) = 1`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
