# 第 39 章　Polynomial：以係數串列表示多項式

> [原始檔 Minilib/Polynomial.lean](../../lean-minilib/Minilib/Polynomial.lean)（201 行）
>
> 直接匯入 [Grind](./005-Grind.md)。
>
> 本檔未新增公理。

## 本章重點

若 a 是多項式的根，可以用線性因子 `x − a` 分解它的求值。

## Lean 定理

[`factor_of_root` 的原始宣告](../../lean-minilib/Minilib/Polynomial.lean#L139)

```lean
theorem factor_of_root {p : Poly R} {a : R} (h : eval p a = 0) :
    ∀ x, eval p x = (x - a) * eval (divLin p a) x := by
  intro x
  rw [eval_eq_divLin p a x, h, add_zero]
```

## 怎麼證明

多項式係數由低次排到高次，求值按 Horner 法遞迴。線性除法逐項重寫原多項式成 `p(a) + (x − a)q(x)`，再把根的條件 `p(a)=0` 代入。等式談的是求值，這容許串列末尾有額外的零。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`Poly`](../../lean-minilib/Minilib/Polynomial.lean#L26)　多項式：係數串列，低次在前。
- [`eval`](../../lean-minilib/Minilib/Polynomial.lean#L35)　求值（Horner）：`eval (a :: p) x = a + x · eval p x`。
- [`eval_mul`](../../lean-minilib/Minilib/Polynomial.lean#L94)　**求值保乘法**：`(p·q)(x) = p(x)·q(x)`。
- [`eval_eq_divLin`](../../lean-minilib/Minilib/Polynomial.lean#L122)　**因式定理（餘式形式）**：`p(x) = (x − a)·q(x) + p(a)`。
- [`card_roots_le`](../../lean-minilib/Minilib/Polynomial.lean#L165)　**根的個數**：域上 `p = q ++ [k]`（`k ≠ 0`，次數 `n = q.length`） 的相異根至多 `n` 個。用因式定理逐一除去 `x − r`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
