# 第 5 章　Grind：讓自動證明認得 Minilib 的環與順序

> [原始檔 Minilib/Grind.lean](../../lean-minilib/Minilib/Grind.lean)（163 行）
>
> 直接匯入 [Order](./004-Order.md)。
>
> 本檔未新增公理。

## 本章重點

在任意 Minilib 交換環上驗證一條環恆等式。交換環是加法與乘法都有交換律、且滿足分配律的代數結構。

## Lean 定理

[`grind_demo_ring` 的原始宣告](../../lean-minilib/Minilib/Grind.lean#L149)

```lean
theorem grind_demo_ring {R : Type} [CommRing R] (a b c : R) :
    a * (b - c) + c * a = a * b := by grind
```

## 怎麼證明

先用 `natCastR` 和 `ofNatR` 把數字字面值接到 Minilib 的 0、1 及加法，再填入 `Lean.Grind.CommRing` 要求的運算與定律。範例中的 `grind` 因此可以展開、合併並消去代數項。有序域還提供順序橋接，逆元則需先用已知非零條件化成乘法。

## 這段 Lean 語法怎麼讀

`[CommRing R]` 請 Lean 自動找 R 的交換環結構。`instance` 登記可由它建出的另一套結構，`where` 後逐欄提供運算及證明。範例的證明本體 `by grind` 會用找到的結構處理等式。

## 同檔可接著讀的宣告

- [`natCastR`](../../lean-minilib/Minilib/Grind.lean#L39)　自然數嵌入（橋接用）：`0 ↦ 0`、`n + 1 ↦ natCastR n + 1`。
- [`intCastR`](../../lean-minilib/Minilib/Grind.lean#L44)　整數嵌入（橋接用）。
- [`grind_demo_subst`](../../lean-minilib/Minilib/Grind.lean#L153)　交換環：由假設代入。
- [`grind_demo_linear`](../../lean-minilib/Minilib/Grind.lean#L158)　有序域：線性不等式（`linarith` 型）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
