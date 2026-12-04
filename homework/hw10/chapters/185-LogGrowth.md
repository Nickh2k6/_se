# 第 185 章　LogGrowth：對數比線性成長慢

> [原始檔 Minilib/LogGrowth.lean](../../lean-minilib/Minilib/LogGrowth.lean)（36 行）
>
> 直接匯入 [ExpGrowth](./070-ExpGrowth.md)。
>
> 本檔未新增公理。

## 本章重點

給任意正 ε，x 夠大時 `log x ≤ εx`。

## Lean 定理

[`log_le_eps_mul` 的原始宣告](../../lean-minilib/Minilib/LogGrowth.lean#L21)

```lean
theorem log_le_eps_mul {ε : Real} (hε : 0 < ε) : ∃ M, ∀ x, M ≤ x → log x ≤ ε * x := by
  obtain ⟨M, hM⟩ := npow_le_eps_exp 1 hε
  refine ⟨exp M, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos M) hx
  have hlog : M ≤ log x := by
    by_cases h : M ≤ log x
    · exact h
    · have := exp_lt_exp (show log x < M by grind); rw [exp_log hx0] at this; grind
  have := hM (log x) hlog
  rw [exp_log hx0] at this
  have e : npow (log x) 1 = log x := by show One.one * log x = log x; exact one_mul _
  rw [e] at this; exact this
```

## 怎麼證明

先從指數比多項式成長快取一次冪的版本，得到 y 夠大時 `y ≤ ε·exp y`。將 y 選成 log x，由 log 的單調性保證它夠大，而 exp 與 log 互逆還原 x。

## 這段 Lean 語法怎麼讀

`obtain ⟨…⟩ := …` 把右邊的存在證明或合取證明拆開，分別給見證和證明取名。需要證存在時，`⟨…⟩` 反過來把選定的資料和它滿足的條件包起來。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
