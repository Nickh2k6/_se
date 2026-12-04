# 第 140 章　FourierOrtho：三角函式的正交性

> [原始檔 Minilib/FourierOrtho.lean](../../lean-minilib/Minilib/FourierOrtho.lean)（200 行）
>
> 直接匯入 [SinSqIntegral](./137-SinSqIntegral.md)、[IntegralCS](./058-IntegralCS.md)、[Polar](./066-Polar.md)。
>
> 本檔未新增公理。

## 本章重點

在完整週期上，自然數倍頻的正弦與餘弦的乘積積分為零。

## Lean 定理

[`integral_sin_cos` 的原始宣告](../../lean-minilib/Minilib/FourierOrtho.lean#L156)

```lean
theorem integral_sin_cos (m n : Nat) :
    integral (fun t => sin (natCast m * t) * cos (natCast n * t)) 0 (pi + pi) = 0
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

以三角加法公式把積轉成和，然後積分每個頻率的正弦。零頻率對應恆零函式，其餘整數倍頻則在區間端點有相同反導函式值。

[證明開頭節錄](../../lean-minilib/Minilib/FourierOrtho.lean#L157)

```lean
:= by
  rcases Nat.le_total n m with h | h
  · have e : (fun t => sin (natCast m * t) * cos (natCast n * t))
        = fun t => inv (1 + 1) * sin (natCast (m + n) * t) + inv (1 + 1) * sin (natCast (m - n) * t) :=
      funext fun t => by
        have hp := (prod_to_sum (natCast m * t) (natCast n * t)).2.2
        rw [natCast_add_mul, show natCast m * t - natCast n * t = natCast (m - n) * t by
```

## 這段 Lean 語法怎麼讀

`funext` 把函式相等化成每個輸入點上的值相等。對 `Set α := α → Prop` 這種謂詞式集合，也可在固定 x 後比較 x 的成員條件。

## 同檔可接著讀的宣告

- [`ndist`](../../lean-minilib/Minilib/FourierOrtho.lean#L96)　`|m − n|`。
- [`integral_cos_nat`](../../lean-minilib/Minilib/FourierOrtho.lean#L48)　**`∫₀^{2π} cos(kx) = 0`**（`k ≥ 1`）。
- [`integral_sin_nat`](../../lean-minilib/Minilib/FourierOrtho.lean#L59)　**`∫₀^{2π} sin(kx) = 0`**（任意 `k`）。
- [`integral_sin_sin`](../../lean-minilib/Minilib/FourierOrtho.lean#L120)　**`∫₀^{2π} sin(mx) sin(nx) = 0`**（`m ≠ n`）。
- [`integral_cos_cos`](../../lean-minilib/Minilib/FourierOrtho.lean#L142)　**`∫₀^{2π} cos(mx) cos(nx) = 0`**（`m ≠ n`）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
