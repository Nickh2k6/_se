# 第 53 章　InverseFun：單調函式的反函式與求導

> [原始檔 Minilib/InverseFun.lean](../../lean-minilib/Minilib/InverseFun.lean)（104 行）
>
> 直接匯入 [RealAnalysis](./014-RealAnalysis.md)。
>
> 本檔未新增公理。

## 本章重點

在定理所指定的區間上，連續且嚴格遞增的函式有反函式，並有反函式求導的結論。

## Lean 定理

[`inverse_function` 的原始宣告](../../lean-minilib/Minilib/InverseFun.lean#L26)

```lean
theorem inverse_function {f : Real → Real} {a b : Real} (hab : a < b) (hc : ContinuousOn f a b)
    (hmono : ∀ x y, a ≤ x → x < y → y ≤ b → f x < f y) :
    ∃ g : Real → Real, (∀ y, f a ≤ y → y ≤ f b → a ≤ g y ∧ g y ≤ b ∧ f (g y) = y) ∧
      (∀ x, a ≤ x → x ≤ b → g (f x) = x) ∧ (∀ x, a < x → x < b → ContinuousAt g (f x)) ∧
      (∀ x d, a < x → x < b → HasDerivAt f x d → d ≠ 0 → HasDerivAt g (f x) (inv d))
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

中間值定理用來找原像，嚴格遞增保證原像唯一。由嚴格單調可用附近點的函式值夾住反函式。求導時把反函式的差商換成原函式差商的倒數，使用導數非零控制分母。

[證明開頭節錄](../../lean-minilib/Minilib/InverseFun.lean#L30)

```lean
:= by
  have hex : ∀ y, f a ≤ y → y ≤ f b → ∃ x, a ≤ x ∧ x ≤ b ∧ f x = y := fun y h1 h2 => IVT (le_of_lt hab) hc h1 h2
  -- 嚴格單調 ⇒ 單射
  have hinj : ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → f x = f y → x = y := fun x y h1 h2 h3 h4 e => by
    rcases le_total x y with h | h
    · rcases em (x = y) with e' | e'
      · exact e'
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
