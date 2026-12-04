# 第 125 章　BernoulliMoments：二項分布的期望與四階動差

> [原始檔 Minilib/BernoulliMoments.lean](../../lean-minilib/Minilib/BernoulliMoments.lean)（189 行）
>
> 直接匯入 [BernoulliProc](./124-BernoulliProc.md)。
>
> 本檔未新增公理。

## 本章重點

成功次數減去平均後，其四次方的期望至多為 `3n²`。期望是把每個可能值依機率加權平均。

## Lean 定理

[`E_dev4_le` 的原始宣告](../../lean-minilib/Minilib/BernoulliMoments.lean#L152)

```lean
theorem E_dev4_le : ∀ n, B.E n (fun k => B.dev n k * B.dev n k * B.dev n k * B.dev n k)
    ≤ 3 * (natCast n * natCast n)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

用最後一步的兩種結果建立期望遞迴。把中心化偏差的四次方展開後，一階交叉項由平均為零抵消，其他項可用較低階動差及 p 的範圍估計。再歸納累積每步的上界。

[證明開頭節錄](../../lean-minilib/Minilib/BernoulliMoments.lean#L154)

```lean
  | 0 => by
    unfold E dev P; show (0 : Real) + (natCast 0 - natCast 0 * B.p) * _ * _ * _ * _ ≤ 3 * (natCast 0 * natCast 0)
    rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    rw [B.E_dev4_succ, show natCast (n + 1) = natCast n + (1 : Real) from rfl]
    have ih := E_dev4_le n
    have hp0 := B.p_nonneg; have hp1 := B.p_le_one
```

## 這段 Lean 語法怎麼讀

每個 `| … => …` 是一個依參數形狀選擇的證明分支。像 `n + 1` 的分支會給一個前驅索引 n，於是能把遞迴公式與較早情況的證明合在一起。

## 同檔可接著讀的宣告

- [`P`](../../lean-minilib/Minilib/BernoulliMoments.lean#L29)　`P(Sₙ = k)`。
- [`E`](../../lean-minilib/Minilib/BernoulliMoments.lean#L46)　**離散期望** `E g(Sₙ)`。
- [`E_succ`](../../lean-minilib/Minilib/BernoulliMoments.lean#L55)　**遞迴** `E (n+1) g = E n ((1 − p) g + p g(· + 1))`。
- [`E_dev`](../../lean-minilib/Minilib/BernoulliMoments.lean#L96)　**均值**：`E(Sₙ − np) = 0`。
- [`E_dev_sq`](../../lean-minilib/Minilib/BernoulliMoments.lean#L106)　**變異數** `E(Sₙ − np)² = np(1 − p)`。
- [`E_dev4_succ`](../../lean-minilib/Minilib/BernoulliMoments.lean#L128)　**四階中心動差的遞迴**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
