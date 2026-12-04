# 第 138 章　LatticeRiemann：等距格點的 Riemann 和

> [原始檔 Minilib/LatticeRiemann.lean](../../lean-minilib/Minilib/LatticeRiemann.lean)（214 行）
>
> 直接匯入 [Integral](./057-Integral.md)。
>
> 本檔未新增公理。

## 本章重點

對連續函式，使用間距趨近零的格點取樣，並使首尾點貼近區間端點，可近似定積分。

## Lean 定理

[`lattice_riemann` 的原始宣告](../../lean-minilib/Minilib/LatticeRiemann.lean#L116)

```lean
theorem lattice_riemann (hf : ∀ x, ContinuousAt f x) {a b : Real} (hab : a < b) {ε : Real} (hε : 0 < ε) :
    ∃ h0, 0 < h0 ∧ ∀ (h c : Real) (k0 m : Nat), 0 < h → h ≤ h0 →
      a < lat c h k0 0 → lat c h k0 0 ≤ a + h → lat c h k0 m ≤ b → b < lat c h k0 (m + 1) →
      LinearOrderedField.abs (partialSum (fun i => h * f (lat c h k0 i)) (m + 1) - integral f a b) ≤ ε
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

每個格點的加權值與小區間積分之差，由一致連續乘區間長度控制。加總各段後積分在相鄰端點接合，再把首尾略長或略短的部分用函式有界性控制。

[證明開頭節錄](../../lean-minilib/Minilib/LatticeRiemann.lean#L119)

```lean
:= by
  obtain ⟨A, hA⟩ : ∃ A, A = b - a + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by grind
  obtain ⟨η, hη⟩ : ∃ η, η = ε * inv (A + A) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact mul_pos hε (inv_pos (by grind))
  have hAη : A * η + A * η = ε := by
    rw [hη]; have := mul_inv_cancel (A + A) (fun e => (show (0 : Real) < A + A by grind).2 e.symm); grind
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`lat`](../../lean-minilib/Minilib/LatticeRiemann.lean#L27)　格點 `c + (k₀ + i)h`。
- [`telescope_integral`](../../lean-minilib/Minilib/LatticeRiemann.lean#L42)　**伸縮**：`∫_{y₀}^{y_m} f = Σ_{i<m} ∫_{yᵢ}^{yᵢ₊₁} f`。
- [`integral_near_const`](../../lean-minilib/Minilib/LatticeRiemann.lean#L58)　在 `[y, y + ℓ]` 上 `|f − f(y)| < η` ⇒ `|∫_y^{y+ℓ} f − ℓ f(y)| ≤ ℓη`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
