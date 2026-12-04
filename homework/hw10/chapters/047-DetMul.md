# 第 47 章　DetMul：行列式的乘法性

> [原始檔 Minilib/DetMul.lean](../../lean-minilib/Minilib/DetMul.lean)（325 行）
>
> 直接匯入 [Det](./046-Det.md)。
>
> 本檔未新增公理。

## 本章重點

對同大小的方陣，乘積的行列式等於個別行列式的乘積。

## Lean 定理

[`det_mul` 的原始宣告](../../lean-minilib/Minilib/DetMul.lean#L301)

```lean
theorem det_mul (n : Nat) (A B : Mat n R) : det n (A * B) = det n A * det n B
```

上面是定理的型別。下方節錄證明本體，變數和假設沿用定理及原檔的宣告。

## 怎麼證明

先證明任何對各列線性、重列即為零的函式，都由它在單位矩陣的值和行列式決定。固定 B 後，`A ↦ det (A·B)` 滿足這些條件，因為乘積的每列只由 A 的對應列線性決定。代單位矩陣即可辨認乘數。

證明分成兩層。

1. `eq_det_mul_one` 先證唯一性。對第一列做標準基底展開，再逐項化成小一階的行列式。位置差帶來換列的符號。
2. 在 `det_mul`，`hupd` 說明先替換 A 的一列再乘 B，等同於替換 AB 的同一列，替換內容是新列乘 B。用它建立 `hlin`、`halt`，便可套唯一性，最後用 `one_mul` 把 IB 化成 B。

[證明開頭節錄](../../lean-minilib/Minilib/DetMul.lean#L301)

```lean
:= by
  have hupd : ∀ (A : Mat n R) (r : Fin n) (w : Fin n → R),
      updateRow A r w * B = updateRow (A * B) r (fun k => sumFin n (fun l => w l * B l k)) :=
    fun A r w => by
      funext i k
      show sumFin n (fun l => updateRow A r w i l * B l k) = updateRow (A * B) r _ i k
      unfold updateRow
```

## 這段 Lean 語法怎麼讀

`fun A : Mat n R => det n (A * B)` 將矩陣 B 留在外部，建立只接 A 的函式。`have hlin` 及 `have halt` 分別供應線性和交錯性的證明，再交給 `eq_det_mul_one`。

## 同檔可接著讀的宣告

- [`Multilinear`](../../lean-minilib/Minilib/DetMul.lean#L28)　`D` 對每一列都線性。
- [`Alternating`](../../lean-minilib/Minilib/DetMul.lean#L33)　`D` 交錯：兩列相同就是 0。
- [`Multilinear.moveRow_eq`](../../lean-minilib/Minilib/DetMul.lean#L208)　**`D(moveRow j) = (−1)ʲ D(I)`**：`moveRow (k + 1)` 交換第 0、`k + 1` 列就是 `moveRow k`。
- [`eq_det_mul_one`](../../lean-minilib/Minilib/DetMul.lean#L239)　**多線性交錯函數由 `D(I)` 決定**：`D A = det A · D(I)`。對 `n` 歸納：把第 0 列依標準基底展開， 第 0 列為 `eⱼ` 時用列運算清掉第 `j` 行，剩下的是子式 `M₀ⱼ` 的多線性交錯函數（歸納假設）， 其值在 `I` 處是 `D(moveRow j) = (−1)ʲ D(I)`。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
