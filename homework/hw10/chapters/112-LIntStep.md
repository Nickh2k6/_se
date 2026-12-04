# 第 112 章　LIntStep：指示函式與階梯函式的積分

> [原始檔 Minilib/LIntStep.lean](../../lean-minilib/Minilib/LIntStep.lean)（154 行）
>
> 直接匯入 [DCT](./111-DCT.md)。
>
> 本檔未新增公理。

## 本章重點

函式在可測集合 A 上等於非負常數 c、其餘為零時，積分等於 `c·μ(A)`。

## Lean 定理

[`hasLInt_indC` 的原始宣告](../../lean-minilib/Minilib/LIntStep.lean#L80)

```lean
theorem hasLInt_indC {A : Set α} (hA : M.meas A) {c : Real} (hc : 0 ≤ c) : HasLInt m (indC A c) (c * m.μ A)
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

依高度做二進分層。每個正門檻的超水平集合只有兩種，低於 c 時是 A，否則為空集。分層和只需計數低於 c 的門檻，再讓層距趨零。階梯函式的一般結果靠有限加法組合。

[證明開頭節錄](../../lean-minilib/Minilib/LIntStep.lean#L80)

```lean
:= by
  have hμ := m.nonneg A hA
  -- `lev·dy → c`
  have key : SeqTendsTo (fun n => natCast (lev c (dy n) (4 ^ n)) * dy n) c := fun ε hε => by
    obtain ⟨N1, hN1⟩ := archimedean c
    obtain ⟨N2, hN2⟩ := dy_tendsTo ε hε
    refine ⟨N1 + N2, fun n hn => ?_⟩
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`indC`](../../lean-minilib/Minilib/LIntStep.lean#L26)　`c·1_A`。
- [`stepF`](../../lean-minilib/Minilib/LIntStep.lean#L121)　階梯函數 `Σ_{k<N} c_k·1_{I_k}`。
- [`hasLInt_step`](../../lean-minilib/Minilib/LIntStep.lean#L146)　**階梯函數的積分**。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
