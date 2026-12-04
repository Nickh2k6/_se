# 第 129 章　StrongLLN：Bernoulli 試驗的強大數法則

> [原始檔 Minilib/StrongLLN.lean](../../lean-minilib/Minilib/StrongLLN.lean)（144 行）
>
> 直接匯入 [BernoulliMarkov](./128-BernoulliMarkov.md)、[BorelCantelli](./113-BorelCantelli.md)、[InvSquares](./074-InvSquares.md)、[LebesgueMeasure](./121-LebesgueMeasure.md)。
>
> 本檔未新增公理。

## 本章重點

存在可測的零測度例外集合，在其外前 n+1 次試驗的成功比例收斂到成功機率 p。索引從 n+1 開始，讓分母一直為正。

## Lean 定理

[`strong_lln` 的原始宣告](../../lean-minilib/Minilib/StrongLLN.lean#L86)

```lean
theorem strong_lln : ∃ N, M.meas N ∧ m.μ N = 0 ∧ ∀ x, x ∉ N →
    SeqTendsTo (fun n => natCast (B.cnt (n + 1) x) * inv (natCast n + 1)) B.p
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

固定誤差門檻時，用四階 Markov 把偏離事件的機率壓在常數乘 `1/n²`。Borel–Cantelli 說每個門檻只會被超過有限次，除了零測集合。再對一列趨零門檻取可數聯集，就能對任何 ε 選出適當門檻。

程式先對每個自然數 j 定義 `Bad j n`，使用跟 j 一起縮小的正門檻。對每個 j，`borel_cantelli` 給出 `limsupSet (Bad j)` 的測度為零。將這些「超標無限次」的集合聯集成 N。若 x 在 N 外，對任一選定的門檻，充分晚的成功比例都落在門檻內。

[證明開頭節錄](../../lean-minilib/Minilib/StrongLLN.lean#L87)

```lean
:= by
  have hBad : ∀ j n, M.meas (B.Bad j n) := fun j n => B.Ev_meas _ _
  have hNj : ∀ j, M.meas (limsupSet (B.Bad j)) := fun j =>
    M.iInter_meas _ fun n => M.iUnion_meas _ fun k => hBad j (n + k)
  have hNj0 : ∀ j, m.μ (limsupSet (B.Bad j)) = 0 := fun j =>
    let ⟨_, hS⟩ := B.bad_summable j; m.borel_cantelli (hBad j) hS
  refine ⟨iUnion fun j => limsupSet (B.Bad j), M.iUnion_meas _ hNj, ?_, ?_⟩
```

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

## 同檔可接著讀的宣告

- [`Bad`](../../lean-minilib/Minilib/StrongLLN.lean#L32)　壞事件 `{|S_{n+1} − (n+1)p| ≥ (n+1)/(j+1)}`。
- [`prob_Bad_le`](../../lean-minilib/Minilib/StrongLLN.lean#L36)　`P(Bad j n) ≤ 3(j+1)⁴/(n+1)²`。
- [`bad_summable`](../../lean-minilib/Minilib/StrongLLN.lean#L69)　對固定的 `j`，`Σₙ P(Bad j n)` 收斂。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
