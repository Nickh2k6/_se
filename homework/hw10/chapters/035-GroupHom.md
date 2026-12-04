# 第 35 章　GroupHom：群同態的核與單射

> [原始檔 Minilib/GroupHom.lean](../../lean-minilib/Minilib/GroupHom.lean)（94 行）
>
> 直接匯入 [Algebra](./003-Algebra.md)、[Set](./011-Set.md)。
>
> 本檔未新增公理。

## 本章重點

群同態為單射，等價於只有單位元會映到單位元。群同態是保持乘法的函式。

## Lean 定理

[`injective_iff_ker` 的原始宣告](../../lean-minilib/Minilib/GroupHom.lean#L74)

```lean
theorem injective_iff_ker {f : G → H} (hf : IsHom f) :
    Function.Injective f ↔ ∀ a, f a = one → a = one := by
  constructor
  · intro hinj a ha
    exact hinj (by rw [ha, hom_one hf])
  · intro hker a b hab
    -- `f(a b⁻¹) = f(a) f(b)⁻¹ = 1` ⇒ `a b⁻¹ = 1` ⇒ `a = b`
    have h1 : f (a * inv b) = one := by rw [hf, hom_inv hf, hab, mul_right_inv]
    have h2 : a * inv b * b = one * b := by rw [hker _ h1]
    rwa [Monoid.mul_assoc, mul_left_inv, Monoid.mul_one, Monoid.one_mul] at h2
```

## 怎麼證明

先由消去律推出同態保單位元和反元素。若兩個元素有同一個像，把其中一個乘上另一個的反元素，所得元素就在核裡。核只有單位元時，乘回去即可得到原元素相等。

## 這段 Lean 語法怎麼讀

`constructor` 把可由兩個部件組成的命題拆開。若目標是 `A ↔ B`，兩個目標是正反方向。若目標是 `A ∧ B`，則分別證明 A 與 B。

## 同檔可接著讀的宣告

- [`IsHom`](../../lean-minilib/Minilib/GroupHom.lean#L25)　群同態：`f(ab) = f(a)f(b)`。
- [`IsSubgroup`](../../lean-minilib/Minilib/GroupHom.lean#L47)　子群：含單位元、對乘法與反元素封閉。
- [`hom_one`](../../lean-minilib/Minilib/GroupHom.lean#L28)　**同態保單位元**：`f(1) = 1`。
- [`hom_inv`](../../lean-minilib/Minilib/GroupHom.lean#L34)　**同態保反元素**：`f(a⁻¹) = f(a)⁻¹`。
- [`ker_isSubgroup`](../../lean-minilib/Minilib/GroupHom.lean#L57)　**核是子群**。
- [`range_isSubgroup`](../../lean-minilib/Minilib/GroupHom.lean#L68)　**像是子群**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
