# 第 90 章　BestApprox：有限正交族的最佳逼近

> [原始檔 Minilib/BestApprox.lean](../../lean-minilib/Minilib/BestApprox.lean)（95 行）
>
> 直接匯入 [InnerProduct](./089-InnerProduct.md)。
>
> 本檔未新增公理。

## 本章重點

由標準正交族構成的投影，在這族向量的線性組合裡最接近原向量。標準正交指向量長度為一，彼此內積為零。

## Lean 定理

[`best_approx` 的原始宣告](../../lean-minilib/Minilib/BestApprox.lean#L72)

```lean
theorem best_approx (u : V) (c : Nat → Real) (n : Nat) :
    inner (add u (smul (-1) (lsum (fun i => inner u (e i)) e n))) (add u (smul (-1) (lsum (fun i => inner u (e i)) e n)))
      ≤ inner (add u (smul (-1) (lsum c e n))) (add u (smul (-1) (lsum c e n))) := by
  rw [dist_sq_expand e horth, dist_sq_expand e horth]
  have h0 : partialSum (fun i => (inner u (e i) - inner u (e i)) * (inner u (e i) - inner u (e i))) n = 0 := by
    rw [partialSum_congr' (v := fun _ => 0) fun i _ => by grind]
    clear horth; induction n with
    | zero => rfl
    | succ n ih => show partialSum (fun _ => (0 : Real)) n + 0 = 0; rw [ih]; grind
  have hnn := partialSum_nonneg (fun i => sq_nonneg (c i - inner u (e i))) n
  rw [h0]; grind
```

## 怎麼證明

先展開兩個線性組合的內積，利用正交性消去交叉項。投影係數是原向量與各基向量的內積，因此任一候選的距離平方，可拆成投影距離平方加上係數差的平方和。

## 這段 Lean 語法怎麼讀

`induction` 依參數的構造分出基本情況和遞推情況。分支名稱後面的變數是這一步新增的資料，`ih` 一類的名稱通常接住較小情況的歸納假設。

## 同檔可接著讀的宣告

- [`dist_sq_expand`](../../lean-minilib/Minilib/BestApprox.lean#L53)　**`‖u − Σ cᵢeᵢ‖² = ‖u‖² − Σ aᵢ² + Σ (cᵢ − aᵢ)²`**。
- [`proj_orth`](../../lean-minilib/Minilib/BestApprox.lean#L87)　**正交分解**：`u − Pu` 與每個 `eⱼ`（`j < n`）正交。
- [`inner_e_lsum`](../../lean-minilib/Minilib/BestApprox.lean#L34)　`⟨eᵢ, Σ dⱼeⱼ⟩ = dᵢ`（`i < n`）。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
