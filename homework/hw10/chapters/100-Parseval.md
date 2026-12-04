# 第 100 章　Parseval：正交展開的 Parseval 恆等式

> [原始檔 Minilib/Parseval.lean](../../lean-minilib/Minilib/Parseval.lean)（129 行）
>
> 直接匯入 [Riesz](./099-Riesz.md)。
>
> 本檔未新增公理。

## 本章重點

對指定的標準正交系，向量能由正交部分和逼近，等價於係數平方和等於向量的範數平方。

## Lean 定理

[`parseval_iff` 的原始宣告](../../lean-minilib/Minilib/Parseval.lean#L97)

```lean
theorem parseval_iff (e : Nat → V) (horth : ∀ i j, inner (e i) (e j) = if i = j then 1 else 0) (u : V) :
    Tendsto (psumV (fun i => inner u (e i)) e) u ↔ HasSum (fun i => inner u (e i) * inner u (e i)) (norm u * norm u)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

展開原向量減部分和的範數平方。正交性讓交叉項消失，留下原範數平方減係數平方的部分和。證明的兩個方向都把同一個非負誤差量帶到極限。

[證明開頭節錄](../../lean-minilib/Minilib/Parseval.lean#L98)

```lean
:= by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (LinearOrderedField.min 1 ε) (lt_min zero_lt_one hε)
    refine ⟨N, fun n hn => ?_⟩
    have a := hN n hn
    have d := dist_sq_partial e horth u n
```

## 這段 Lean 語法怎麼讀

`constructor` 把可由兩個部件組成的命題拆開。若目標是 `A ↔ B`，兩個目標是正反方向。若目標是 `A ∧ B`，則分別證明 A 與 B。

## 同檔可接著讀的宣告

- [`psumV`](../../lean-minilib/Minilib/Parseval.lean#L29)　部分和 `Σ_{i<n} cᵢeᵢ`。
- [`dist_sq_partial`](../../lean-minilib/Minilib/Parseval.lean#L61)　**`‖u − Sₙ‖² = ‖u‖² − Σ cᵢ²`**。
- [`bessel_h`](../../lean-minilib/Minilib/Parseval.lean#L92)　**Bessel 不等式**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
