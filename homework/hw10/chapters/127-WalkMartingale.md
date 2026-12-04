# 第 127 章　WalkMartingale：隨機漫步平方經補償後的鞅

> [原始檔 Minilib/WalkMartingale.lean](../../lean-minilib/Minilib/WalkMartingale.lean)（82 行）
>
> 直接匯入 [RandomWalk](./126-RandomWalk.md)。
>
> 本檔未新增公理。

## 本章重點

簡單對稱隨機漫步的平方減去步數，有鞅性質。鞅在此透過由過去決定的事件上的平均增量為零來表達。

## Lean 定理

[`sq_martingale` 的原始宣告](../../lean-minilib/Minilib/WalkMartingale.lean#L67)

```lean
theorem sq_martingale (hp : B.p + B.p = 1) (n : Nat) {E : Set α} (hE : M.meas E)
    (hd : Determined B.A n E) :
    B.incr E n (fun k => (1 + 1) * ((1 + 1) * natCast k - natCast n)) = 0 :=
  B.transform_martingale hp n hE hd _
```

## 怎麼證明

用一步平方展開，減掉步數提供的常數修正，只剩目前位置乘下一步增量。將過去事件按目前成功數分層。每層的位置固定，下一步對稱且獨立，所以各層的加權平均增量為零。

## 這段 Lean 語法怎麼讀

`:=` 後直接放證明項時，可以把已證的定理當作函式來用，依次給它所需的參數和假設。Lean 會檢查所得證明的型別等於冒號後的命題。

## 同檔可接著讀的宣告

- [`incr`](../../lean-minilib/Minilib/WalkMartingale.lean#L40)　在 `E` 上對 `g(cnt n)·Xₙ` 的「積分」（有限和）。
- [`transform_martingale`](../../lean-minilib/Minilib/WalkMartingale.lean#L44)　**鞅變換是鞅**（`p = 1/2`）。
- [`M_step`](../../lean-minilib/Minilib/WalkMartingale.lean#L59)　**逐路徑**：`(Sₙ₊₁² − (n + 1)) − (Sₙ² − n) = 2 Sₙ Xₙ`。
- [`ito_sum_martingale`](../../lean-minilib/Minilib/WalkMartingale.lean#L73)　**離散 Itô 和 `Σ Sₖ Xₖ` 是鞅**（`p = 1/2`）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
