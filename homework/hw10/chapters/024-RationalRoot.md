# 第 24 章　RationalRoot：整係數多項式的有理根

> [原始檔 Minilib/RationalRoot.lean](../../lean-minilib/Minilib/RationalRoot.lean)（67 行）
>
> 直接匯入 [NumberTheory](./007-NumberTheory.md)。
>
> 本檔未新增公理。

## 本章重點

對已約分的根 p/q，把分母消掉後，分子整除常數項，分母整除最高次係數。

## Lean 定理

[`rational_root` 的原始宣告](../../lean-minilib/Minilib/RationalRoot.lean#L41)

```lean
theorem rational_root (a : Nat → Int) (n : Nat) {p q : Int} (hpq : Int.gcd p q = 1)
    (h : sumZ (fun i => a i * p ^ i * q ^ (n - i)) (n + 1) = 0) : p ∣ a 0 ∧ q ∣ a n
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把清分母後的和分別隔離常數項與最高次項。其餘項共同含 p 或 q，於是得到對兩端項的整除性。再藉 p、q 互質，把端點項所帶的另一個冪次消去。

[證明開頭節錄](../../lean-minilib/Minilib/RationalRoot.lean#L42)

```lean
:= by
  constructor
  · rw [sumZ_shift] at h
    have hd : p ∣ sumZ (fun j => a (j + 1) * p ^ (j + 1) * q ^ (n - (j + 1))) n :=
      dvd_sumZ fun j _ => ⟨a (j + 1) * p ^ j * q ^ (n - (j + 1)), by rw [Int.pow_succ]; grind⟩
    have h0 : p ∣ a 0 * p ^ 0 * q ^ (n - 0) := by
      have : a 0 * p ^ 0 * q ^ (n - 0) = -sumZ (fun j => a (j + 1) * p ^ (j + 1) * q ^ (n - (j + 1))) n := by omega
```

## 這段 Lean 語法怎麼讀

`constructor` 把可由兩個部件組成的命題拆開。若目標是 `A ↔ B`，兩個目標是正反方向。若目標是 `A ∧ B`，則分別證明 A 與 B。

## 同檔可接著讀的宣告

- [`sumZ`](../../lean-minilib/Minilib/RationalRoot.lean#L20)　整數的和 `f 0 + ⋯ + f (n − 1)`。
- [`int_dvd_of_dvd_mul`](../../lean-minilib/Minilib/RationalRoot.lean#L36)　`gcd(p, b) = 1`、`p ∣ a·b` ⇒ `p ∣ a`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
