# 第 200 章　Holder：有限和的 Hölder 不等式

> [原始檔 Minilib/Holder.lean](../../lean-minilib/Minilib/Holder.lean)（86 行）
>
> 直接匯入 [Young](./199-Young.md)、[JensenN](./079-JensenN.md)。
>
> 本檔未新增公理。

## 本章重點

在正項及共軛指數條件下，乘積的有限和由兩個次方和各自開對應次方後的乘積控制。

## Lean 定理

[`holder` 的原始宣告](../../lean-minilib/Minilib/Holder.lean#L36)

```lean
theorem holder {a b : Nat → Real} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {p q : Real}
    (hp : 0 < p) (hq : 0 < q) (hpq : inv p + inv q = 1) (n : Nat) :
    partialSum (fun k => a k * b k) (n + 1)
      ≤ rpow (partialSum (fun k => rpow (a k) p) (n + 1)) (inv p)
        * rpow (partialSum (fun k => rpow (b k) q) (n + 1)) (inv q)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

把兩列分別除以各自的次方和所定的正尺度，令正規化後兩列的次方和各為 1。逐項用 Young 不等式並相加，以倒數指數和為 1 得界，最後乘回尺度。

[證明開頭節錄](../../lean-minilib/Minilib/Holder.lean#L40)

```lean
:= by
  generalize hP : partialSum (fun k => rpow (a k) p) (n + 1) = P
  generalize hQ : partialSum (fun k => rpow (b k) q) (n + 1) = Q
  have hP0 : 0 < P := by rw [← hP]; exact partialSum_pos (fun k => rpow_pos _ _) n
  have hQ0 : 0 < Q := by rw [← hQ]; exact partialSum_pos (fun k => rpow_pos _ _) n
  obtain ⟨α, hα⟩ : ∃ α, α = rpow P (inv p) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = rpow Q (inv q) := ⟨_, rfl⟩
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
