# 第 199 章　Young：互為共軛指數的 Young 不等式

> [原始檔 Minilib/Young.lean](../../lean-minilib/Minilib/Young.lean)（62 行）
>
> 直接匯入 [Rpow](./198-Rpow.md)、[ExpIneq](./068-ExpIneq.md)。
>
> 本檔未新增公理。

## 本章重點

正數 a、b 與滿足倒數和為 1 的正指數 p、q，有 `ab ≤ a^p/p + b^q/q`。

## Lean 定理

[`young` 的原始宣告](../../lean-minilib/Minilib/Young.lean#L48)

```lean
theorem young {a b p q : Real} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hpq : inv p + inv q = 1) :
    a * b ≤ inv p * rpow a p + inv q * rpow b q := by
  have ip : inv p * p = 1 := inv_mul_cancel p (fun e => hp.2 e.symm)
  have iq : inv q * q = 1 := inv_mul_cancel q (fun e => hq.2 e.symm)
  have h := two_point_am_gm (inv_pos hp) (inv_pos hq) hpq (rpow_pos a p) (rpow_pos b q)
  rw [log_rpow, log_rpow] at h
  have e : inv p * (p * log a) + inv q * (q * log b) = log a + log b := by
    rw [← mul_assoc, ip, ← mul_assoc, iq, one_mul, one_mul]
  rw [e, exp_add, exp_log ha, exp_log hb] at h
  exact h
```

## 怎麼證明

對 `a^p`、`b^q` 用兩點加權算幾不等式，權重選 `1/p` 和 `1/q`。實數冪的法則把加權幾何平均化成 ab。

## 這段 Lean 語法怎麼讀

`hp.2` 取出 Minilib 的嚴格不等式證明中的不相等部分。`fun e => hp.2 e.symm` 將等式方向倒過來，提供 `p ≠ 0` 給消去倒數的引理。

## 同檔可接著讀的宣告

- [`two_point_am_gm`](../../lean-minilib/Minilib/Young.lean#L24)　兩點加權算幾 `exp(s log A + t log B) ≤ sA + tB`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
