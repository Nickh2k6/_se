# 第 152 章　CurveRigid：平移與旋轉保留曲率

> [原始檔 Minilib/CurveRigid.lean](../../lean-minilib/Minilib/CurveRigid.lean)（64 行）
>
> 直接匯入 [PlaneCurve](./151-PlaneCurve.md)。
>
> 本檔未新增公理。

## 本章重點

程式先證明旋轉曲線的一、二階導數保持曲率。平移只多了一個常量，導數不變，因此同一套計算也說明平移的情況。

## Lean 定理

[`curvature_rot` 的原始宣告](../../lean-minilib/Minilib/CurveRigid.lean#L41)

```lean
theorem curvature_rot {c s : Real} (hcs : c * c + s * s = 1) (x' y' x'' y'' : Real → Real) (t : Real) :
    curvature (rotX c s x' y') (rotY c s x' y') (rotX c s x'' y'') (rotY c s x'' y'') t
      = curvature x' y' x'' y'' t := by
  unfold curvature speed; rw [curvNum_rot hcs, speedSq_rot hcs]
```

## 怎麼證明

平移的導數為零，一、二階導數因而只受同一個旋轉。展開速率平方和曲率分子，交叉項消去，剩下的因子為 `c²+s²=1`。分子分母保持原值，曲率便一致。

## 這段 Lean 語法怎麼讀

`rw [引理]` 依等式改寫目標。在引理前加 `←` 時使用反方向，寫 `at h` 則指定改寫已知事實 h。

## 同檔可接著讀的宣告

- [`rotX`](../../lean-minilib/Minilib/CurveRigid.lean#L22)　旋轉後的向量場 `(cu − sv, su + cv)`。
- [`graph_curvature`](../../lean-minilib/Minilib/CurveRigid.lean#L57)　**函數圖形的曲率** `κ = f''/(1 + f'²)^{3/2}`。
- [`curvNum_rot`](../../lean-minilib/Minilib/CurveRigid.lean#L26)　旋轉保持曲率分子。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
