# 第 10 章　Nicomachus：立方和是三角數的平方

> [原始檔 Minilib/Nicomachus.lean](../../lean-minilib/Minilib/Nicomachus.lean)（50 行）
>
> 直接匯入 [NumberTheory](./007-NumberTheory.md)。
>
> 本檔未新增公理。

## 本章重點

從 1 到 n 的立方和等於從 1 到 n 的整數和的平方。

## Lean 定理

[`nicomachus` 的原始宣告](../../lean-minilib/Minilib/Nicomachus.lean#L42)

```lean
theorem nicomachus (n : Nat) : cubeSum n = triSum n * triSum n := by
  have h1 := two_mul_triSum n; have h2 := four_mul_cubeSum n
  rw [← h1] at h2
  have : 4 * cubeSum n = 4 * (triSum n * triSum n) := by rw [h2]; grind
  omega
```

## 怎麼證明

對 n 歸納，先分別算出兩倍整數和與四倍立方和的封閉形式。將 `2·triSum n = n(n+1)` 平方，右邊正好是 `4·cubeSum n`。最後消去共同的因子 4，全程可在自然數上進行。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`triSum`](../../lean-minilib/Minilib/Nicomachus.lean#L20)　`1 + 2 + ⋯ + n`。
- [`cubeSum`](../../lean-minilib/Minilib/Nicomachus.lean#L25)　`1³ + 2³ + ⋯ + n³`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
