# 第 52 章　Calculus：微積分的匯入入口

> [原始檔 Minilib/Calculus.lean](../../lean-minilib/Minilib/Calculus.lean)（17 行）
>
> 直接匯入 [Order](./004-Order.md)、[Real](./012-Real.md)、[Limits](./013-Limits.md)、[RealAnalysis](./014-RealAnalysis.md)。
>
> 本檔未新增公理。

## 本章重點

這個模組讓讀者用一條 `import` 載入有序域、實數、極限與微分和實分析基本定理。

## 原始碼與讀法

```lean
import Minilib.Order
import Minilib.Real
import Minilib.Limits
import Minilib.RealAnalysis
```

`import Minilib.Order` 讀取的是模組名稱。Lean 將點號分隔的路徑對應到專案中的 Lean 模組。這個檔案只含四條 `import`，所以本章的證明要到上述四個來源章節閱讀。

## 這些模組怎麼接起來

四個匯入對應不同工作。先用 `Order` 處理大小關係，再用 `Real` 與 `Limits` 取得實數和極限定義，最後用 `RealAnalysis` 的中間值及均值定理銜接微積分應用。

[第 1 章 Lean 語法](./001-LeanSyntax.md) · [回全書目錄](../README.md)
