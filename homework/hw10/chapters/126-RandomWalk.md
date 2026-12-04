# 第 126 章　RandomWalk：簡單隨機漫步與離散 Itô 公式

> [原始檔 Minilib/RandomWalk.lean](../../lean-minilib/Minilib/RandomWalk.lean)（88 行）
>
> 直接匯入 [BernoulliMoments](./125-BernoulliMoments.md)。
>
> 本檔未新增公理。

## 本章重點

前 n 步的 `2Σ SₖXₖ` 等於 `Sₙ²−n`。其中 `Sₖ` 是第 k 步前的位置，`Xₖ` 是這一步的增量。

## Lean 定理

[`discrete_ito` 的原始宣告](../../lean-minilib/Minilib/RandomWalk.lean#L52)

```lean
theorem discrete_ito (x : α) : ∀ n,
    (1 + 1) * partialSum (fun k => B.S k x * B.X k x) n = B.S n x * B.S n x - natCast n
  | 0 => by
    show (1 + 1) * (0 : Real) = (0 : Real) * 0 - natCast 0; rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    show (1 + 1) * (partialSum (fun k => B.S k x * B.X k x) n + B.S n x * B.X n x)
      = (B.S n x + B.X n x) * (B.S n x + B.X n x) - (natCast n + 1)
    have ih := discrete_ito x n; have hx := B.X_sq n x
    grind
```

## 怎麼證明

將下一步位置寫成目前位置加上 `X`。平方展開後，交叉項是 `2SX`，而 `X` 只能是 1 或 −1，故 `X²=1`。在整段重複使用這個等式就能讀出累積修正。

## 這段 Lean 語法怎麼讀

每個 `| … => …` 是一個依參數形狀選擇的證明分支。像 `n + 1` 的分支會給一個前驅索引 n，於是能把遞迴公式與較早情況的證明合在一起。

## 同檔可接著讀的宣告

- [`X`](../../lean-minilib/Minilib/RandomWalk.lean#L34)　第 `k` 步 `Xₖ = ±1`。
- [`S`](../../lean-minilib/Minilib/RandomWalk.lean#L37)　隨機漫步 `Sₙ = Σ_{k<n} Xₖ`。
- [`martingale_increment`](../../lean-minilib/Minilib/RandomWalk.lean#L63)　**鞅性質**（`p = 1/2`）：增量在過去的每個事件上平均為 0。
- [`E_S_sq`](../../lean-minilib/Minilib/RandomWalk.lean#L68)　**`E Sₙ² = n`**（`p = 1/2`），以成功數的分布計算。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
