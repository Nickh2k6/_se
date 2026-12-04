# 第 103 章　TaylorN：帶 Lagrange 餘項的 Taylor 定理

> [原始檔 Minilib/TaylorN.lean](../../lean-minilib/Minilib/TaylorN.lean)（103 行）
>
> 直接匯入 [Exp](./060-Exp.md)。
>
> 本檔未新增公理。

## 本章重點

函式值可表示成基點的有限 Taylor 和，再加上某個中間點的高一階導數所決定的餘項。

## Lean 定理

[`taylor` 的原始宣告](../../lean-minilib/Minilib/TaylorN.lean#L62)

```lean
theorem taylor (f : Nat → Real → Real) {a x : Real} (n : Nat) (hax : a < x)
    (hd : ∀ k, k ≤ n → ∀ t, a ≤ t → t ≤ x → HasDerivAt (f k) t (f (k + 1) t)) :
    ∃ ξ, a < ξ ∧ ξ < x ∧
      f 0 x - taylorSum f x a n = f (n + 1) ξ * expTerm (x - a) (n + 1)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

固定欲求值的 x，把展開中心 t 當變數。微分所得的相鄰項大多互相抵消，只留最高階。再加入量身設定的餘項，讓兩個端點相等，套 Rolle 定理取得導數為零的中間點。

[證明開頭節錄](../../lean-minilib/Minilib/TaylorN.lean#L65)

```lean
:= by
  have hE := expTerm_pos (sub_pos hax) (n + 1)
  have hEk := Field.mul_inv_cancel _ (Ne.symm hE.right)
  obtain ⟨M, hM⟩ : ∃ M, M = (f 0 x - taylorSum f x a n) * Field.inv (expTerm (x - a) (n + 1)) := ⟨_, rfl⟩
  let g : Real → Real := fun t => f 0 x - taylorSum f x t n - M * expTerm (x - t) (n + 1)
  have hg : ∀ t, a ≤ t → t ≤ x → HasDerivAt g t (-(f (n + 1) t * expTerm (x - t) n) + M * expTerm (x - t) n) :=
    fun t h1 h2 => deriv_eq_of (deriv_sub (deriv_sub (deriv_const _ t)
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`taylorSum`](../../lean-minilib/Minilib/TaylorN.lean#L39)　Taylor 和 `S(t) = Σ_{k < n+1} f⁽ᵏ⁾(t)·(x − t)ᵏ/k!`。
- [`deriv_taylorSum`](../../lean-minilib/Minilib/TaylorN.lean#L43)　**伸縮**：`S'(t) = f⁽ⁿ⁺¹⁾(t)·(x − t)ⁿ/n!`。
- [`deriv_expTerm_sub`](../../lean-minilib/Minilib/TaylorN.lean#L33)　`t ↦ (x − t)^{k+1}/(k + 1)!` 的導數是 `−(x − t)ᵏ/k!`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
