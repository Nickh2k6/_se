# 第 163 章　ProbStat：機率與統計層的匯入彙總檔

> 原始檔：`Minilib/ProbStat.lean`（約 15 行）　依賴：`Prob`（第 160 章）、`Stats`（第 161 章）、`DiscreteProb`（第 162 章）　新增公理：無

## 本章重點

這一章**沒有任何新的定義或定理**。`ProbStat.lean` 是一個「彙總檔」（umbrella file）：它只做一件事——一次匯入機率與統計層的三個模組 `Prob`、`Stats`、`DiscreteProb`。它存在的理由是**相容性**：早期這三個模組的內容可能放在同一個檔案裡，舊程式寫的是 `import Minilib.ProbStat`；拆檔之後保留這個名字，舊的 `import` 就不必改。讀完這章，你會知道「彙總檔」是什麼、怎麼讀它的說明表格，以及機率統計層三個檔案各自負責什麼。

## 數學背景

本章沒有新的數學，但它的說明文件剛好是機率統計層的一張「地圖」，值得順便回顧：

- **機率公理**（第 160 章，`Prob`）：用型別類別 `ProbSpace` 描述「一個樣本空間 Ω 上的機率 P」，要求 P 非負、`P(∅) = 0`、`P(全集) = 1`、不相交事件的機率可相加。從這幾條推出補集公式、包含互斥原理、條件機率、Bayes 定理、獨立性等。
- **有限統計**（第 161 章，`Stats`）：對一串實數（`List Real`）定義總和 `listSum`、平均數 `mean`、變異數 `variance`，並證明它們的基本性質（例如變異數非負）。
- **離散機率**（第 162 章，`DiscreteProb`）：把前兩者接起來——均勻分佈是 `ProbSpace` 的具體模型、n 個事件的全機率公式、期望值、Markov 與 Chebyshev 不等式、二項分布與弱大數法則。

## 定義與符號

本章沒有新定義。整個檔案就是一段說明文件加上三行 `import`：

```lean
/-
# Minilib.ProbStat

機率與統計層的**匯入彙總檔**（相容舊的 `import Minilib.ProbStat`）。

| 檔案 | 內容 | 公理 |
|---|---|---|
| `Minilib.Prob` | 機率公理（`ProbSpace`）、Bayes、獨立性 | 類別欄位 |
| `Minilib.Stats` | 有限統計：總和、平均數、變異數 | 0 |
| `Minilib.DiscreteProb` | 均勻模型、n-ary 全機率、期望值、Markov、Chebyshev | 0 |
-/

import Minilib.Prob
import Minilib.Stats
import Minilib.DiscreteProb
```

逐段說明：

- `/- … -/` 是 Lean 的**多行註解**。這裡用 Markdown 寫了一張表，列出三個子模組的內容與「用了多少公理」。
- 表格中「公理」這一欄：
  - `Prob` 寫的是「**類別欄位**」。意思是：機率的五條規則（非負、空集為 0、全集為 1、可加性……）並不是用 Lean 的 `axiom` 關鍵字宣告的全域公理，而是型別類別 `ProbSpace` 的**欄位**（field）。差別很重要：全域公理對整個程式庫永遠成立；類別欄位則是「**假設**」——只有在你手上真的有一個 `ProbSpace Ω` 的實例時，才能用這些規則。第 162 章的 `uniformProbSpace` 就是實際造出一個這樣的實例，證明這組假設不是空談。
  - `Stats` 和 `DiscreteProb` 都是 0，表示沒有新增任何公理。
- 三行 `import`：任何寫了 `import Minilib.ProbStat` 的檔案，都會一次拿到這三個模組裡的所有定義與定理。`import` 是有遞移性的，所以也會連帶取得它們依賴的模組（例如 `Set`、`Real`、`Binomial`、`Sequence`）。

## 招牌定理精講

本章沒有定理可以精講。如果想看機率統計層最具代表性的定理，建議回到：

- 第 160 章：`bayes`（Bayes 定理）、`p_union`（兩個事件的包含互斥原理）。
- 第 162 章：`markov`（Markov 不等式）、`binom_var`（二項分布變異數 `np(1 − p)`）、`weak_lln_tendsTo`（弱大數法則）。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| （無） | 本檔只有 `import`，沒有任何 `def` 或 `theorem` | — |

## 本章值得注意的 Lean 寫法

- **彙總檔（umbrella file）**：一個只有 `import` 的檔案。好處是使用者只要記一個名字；壞處是會匯入比實際需要更多的東西，讓編譯變慢一點。本庫的新模組通常直接 `import` 真正需要的子模組（例如第 162 章匯入的是 `Prob`、`Stats` 而不是 `ProbStat`），彙總檔主要是給舊程式和最上層的 `Minilib.lean` 用。
- **模組名稱與檔案路徑的對應**：`import Minilib.Prob` 對應到檔案 `Minilib/Prob.lean`，點號 `.` 就是資料夾分隔。
- **`/- … -/` 與 `/-- … -/`、`/-! … -/` 的差別**：`/- … -/` 是一般註解；`/-- … -/` 是緊貼在宣告前的**文件註解**（docstring），會附在該定理上；`/-! … -/` 是**模組／段落文件**，常用在檔案開頭或分節標題。本檔開頭用的是一般註解 `/- … -/`。

## 小結

`ProbStat` 只是把第 160–162 章的機率與統計層打包成一個匯入名稱，本身沒有數學內容；它的說明表格則提醒我們：機率公理在本庫是以「類別欄位」的形式出現，而不是全域公理。在程式庫中，目前只有最上層的 `Minilib.lean` 匯入這個彙總檔；後續真正用到機率結果的模組（例如第 164 章 `Weierstrass`）是直接匯入 `DiscreteProb`。
