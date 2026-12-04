# 第 116 章　LebesgueOuter：用開區間覆蓋構作外測度

> [原始檔 Minilib/LebesgueOuter.lean](../../lean-minilib/Minilib/LebesgueOuter.lean)（166 行）
>
> 直接匯入 [DoubleSeries](./088-DoubleSeries.md)、[OuterMeasure](./115-OuterMeasure.md)。
>
> 本檔未新增公理。

## 本章重點

在單位區間上，由開區間覆蓋定出的外測度滿足可數次可加性。

## Lean 定理

[`lebOuter_iUnion_le` 的原始宣告](../../lean-minilib/Minilib/LebesgueOuter.lean#L118)

```lean
theorem lebOuter_iUnion_le (A : Nat → Set Real) (S : Real) (hS : HasSum (fun n => lebOuter (A n)) S) :
    lebOuter (iUnion A) ≤ S
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

對每個集合取一個總長接近下確界的區間覆蓋，將額外誤差分成可求和的一列。用二重枚舉把整批覆蓋排成單一列，控制總長後再讓額外誤差任意小。

[證明開頭節錄](../../lean-minilib/Minilib/LebesgueOuter.lean#L119)

```lean
:= by
  have key : ∀ ε, 0 < ε → lebOuter (iUnion A) ≤ S + ε := fun ε hε => by
    obtain ⟨w, hw, hwS⟩ := exists_pos_weights hε
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice fun n => exists_cover_lt (A n) (hw n)
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice fun n =>
      (let ⟨a, b, h1, h2⟩ := (hc n).1; (⟨(a, b), h1, h2⟩ : ∃ ab : (Nat → Real) × (Nat → Real),
        Covers ab.1 ab.2 (A n) ∧ HasSum (fun k => ab.2 k - ab.1 k) (c n)))
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`Covers`](../../lean-minilib/Minilib/LebesgueOuter.lean#L37)　開區間列覆蓋 `A ∩ [0, 1]`。
- [`coverSums`](../../lean-minilib/Minilib/LebesgueOuter.lean#L41)　所有覆蓋的總長。
- [`exists_glb`](../../lean-minilib/Minilib/LebesgueOuter.lean#L27)　**下確界存在**：非空、有下界的實數集合有最大下界。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
