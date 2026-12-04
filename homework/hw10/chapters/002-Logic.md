# 第 2 章　Logic：命題邏輯與一階邏輯的最小核心

> 原始檔：`Minilib/Logic.lean`（約 181 行）　依賴：無（只用 Lean core）　新增公理：`em`（排中律）

## 本章重點

- 這一章是整個 Minilib 的「地基的地基」：它宣告了全函式庫**第一條、也是邏輯層唯一的一條公理** `em`（排中律：每個命題非真即假）。
- 有了 `em`，就能證明「反證法」`by_contra`、「雙重否定消去」`dne`，以及一批需要經典邏輯的等價式，例如德摩根律合取版 `demorgan_and`、`not_imp`、`not_forall`。
- 其餘像交換律、結合律、分配律、德摩根律析取版等，則是**不需要排中律**、直接用 Lean 內建邏輯就能證的定理。
- 最後還附上 Peano 公理的兩條（由 Lean 內建的 `Nat` 自動保證）和一個漂亮的小定理：**Russell 悖論** `russell`。
- 後面第 3 章（`Algebra`）、第 7 章（`NumberTheory`）、第 11 章（`Set`）都直接 `import` 本章；之後各章只要說「用反證法」，追根究柢都回到這裡的 `em`。

## 數學背景

### 命題、證明與「經典 vs. 直覺主義」

在 Lean 裡，**命題**（`Prop`）就是「一句可能對、可能錯的數學敘述」，而**證明**是一個「型別為這個命題的值」（這叫 Curry–Howard 對應，第 1 章有介紹）。例如：

- 證明 `p ∧ q`（p 且 q）＝ 同時拿出 `p` 的證明和 `q` 的證明，寫成 `⟨hp, hq⟩`。
- 證明 `p → q`（p 蘊含 q）＝ 寫一個函式：給我 `p` 的證明，我就還你 `q` 的證明。
- `¬ p`（非 p）在 Lean 裡**定義成** `p → False`：「只要你給我 p 的證明，我就能推出矛盾」。

Lean 的核心邏輯本身是**直覺主義邏輯**（intuitionistic logic，又叫構造性邏輯）：要證明「存在某個 x」就得真的把 x 造出來；要證明「p 或 q」就得說清楚是哪一邊成立。在這種邏輯裡，**排中律** `p ∨ ¬p` 並不能自動證明——因為對一個未解決的猜想 p，我們根本不知道是哪一邊。

一般大學數學用的是**經典邏輯**（classical logic）：我們預設任何命題「不是真就是假」。這就是本章加入的公理 `em`（excluded middle 的縮寫）。有了它，你在微積分課學到的「假設不成立，推出矛盾，所以成立」（反證法）就合法了。

> 小提醒：Lean core 其實自己也有 `Classical.em`（從選擇公理推出來的）。Minilib 刻意自己宣告一條 `Minilib.em`，讓「本庫哪些定理用到經典邏輯」可以用 `#print axioms 定理名` 清楚追蹤（見專案的 `doc/axioms.md`）。

### 哪些定律需要排中律？

本章的註解很細心地標出了這件事，整理如下：

| 需要 `em` 的 | 不需要 `em` 的（直覺主義可證） |
|---|---|
| `by_contra`、`dne`、`not_not` 的「⇒」方向 | `imp_refl`、`imp_trans`、`and_comm`、`and_assoc`、`or_comm`、`or_assoc` |
| `demorgan_and`（`¬(p∧q) → ¬p∨¬q`） | `demorgan_or`（兩個方向都不需要） |
| `not_imp`、`not_false_iff_true` | `contraposition`（逆否：`(p→q) → (¬q→¬p)`） |
| `not_forall`（`¬∀ → ∃¬`） | `forall_and_distrib`、`exists_or_distrib` |
| `and_or_distrib_left`、`or_and_distrib_left` 的其中一個方向（原始碼的寫法用到 `em`） | `russell`（Russell 悖論） |

直覺：凡是「從否定的資訊**生出**正面的東西」（例如從 `¬¬p` 得到 `p`、從 `¬∀` 得到一個具體的反例 `∃`），通常都需要排中律。

### Russell 悖論

1901 年 Russell 發現：如果允許「所有不包含自己的集合所成的集合」`R = {x | x ∉ x}`，那麼問「`R ∈ R` 嗎？」就會得到 `R ∈ R ⇔ R ∉ R`，矛盾。這個論證的骨架其實跟集合無關，只是一個關係 `r`：不存在 `s` 使得「`r x s` ⇔ `¬ r x x`」對所有 `x` 成立。大家熟悉的「理髮師悖論」（理髮師只幫『不自己刮鬍子的人』刮鬍子，那他幫不幫自己刮？）就是同一件事。

## 定義與符號

本章沒有 `def` 或 `structure`，只有一條公理和一系列定理。檔案開頭有幾行設定值得說明：

```lean
set_option autoImplicit false

universe u

namespace Minilib
```

- `set_option autoImplicit false`：關掉「自動隱式參數」。預設下，Lean 看到沒宣告過的變數名（例如打錯字的 `α`）會自動幫你當成參數；關掉後打錯字會直接報錯，比較安全。Minilib 每個檔案都有這行。
- `universe u`：宣告一個**宇宙層級**變數 `u`。Lean 的型別有層級（`Sort 0 = Prop`、`Sort 1 = Type`、……），寫 `{α : Sort u}` 表示「α 可以是任何層級的型別，甚至是命題」，讓量詞定理盡可能通用。
- `namespace Minilib … end Minilib`：本章所有名稱前面都會加上 `Minilib.`，例如 `Minilib.em`、`Minilib.not_not`，避免和 Lean core 內建的同名定理（例如 core 也有 `not_not`）衝突。

唯一的公理：

```lean
/-- 排中律：每個命題非真即假。 -/
axiom em (p : Prop) : p ∨ ¬ p
```

- `axiom`：宣告一條**不需要證明、直接接受**的敘述。Lean 不會檢查它對不對，所以公理越少越好。
- `(p : Prop)`：對任意命題 `p`。
- `p ∨ ¬ p`：`p` 成立，或 `¬p` 成立。

使用方式：`em p` 就是一個 `p ∨ ¬p` 的證明，接著用 `cases em p with | inl hp => … | inr hnp => …` 分成「p 真」和「p 假」兩種情況討論。

## 招牌定理精講

### 定理：`Minilib.by_contra`

- **Lean 敘述**：

```lean
theorem by_contra {p : Prop} (h : ¬ p → False) : p := by
```

- **白話翻譯**：
  - `{p : Prop}`：任意一個命題 `p`（大括號表示這是**隱式參數**，使用時 Lean 會自己推斷，不必手寫）。
  - `(h : ¬ p → False)`：假設「如果 p 不成立，就會推出矛盾」。
  - 結論 `p`：那麼 p 成立。
  - 一句話：**反證法**——假設 p 不成立會導致矛盾，則 p 成立。

- **證明思路**：用排中律分兩種情況。如果 p 本來就成立，直接完成；如果 ¬p 成立，把它餵給 `h` 得到 `False`（矛盾），而從矛盾可以推出任何東西（包括 p）。

- **Lean 證明逐段解說**：

```lean
  cases em p with
  | inl hp => exact hp
  | inr hnp => exact absurd hnp h
```

  - `cases em p with`：對「`p ∨ ¬p`」這個證明做**分情況**。`∨` 有兩個建構子：`Or.inl`（左邊成立）與 `Or.inr`（右邊成立）。
  - `| inl hp => exact hp`：左邊情況，拿到 `hp : p`，直接交出。
  - `| inr hnp => exact absurd hnp h`：右邊情況，拿到 `hnp : ¬p`。`absurd` 是 Lean core 的函式，型別是 `absurd : a → ¬a → b`——「如果同時有 a 和 ¬a，就能得到任何 b」。這裡 `a` 取 `¬p`，`hnp : ¬p` 是「a」，而 `h : ¬p → False` 正好就是 `¬(¬p)`（因為 `¬x` 的定義就是 `x → False`），所以 `absurd hnp h : p`。

接下來的 `dne`（雙重否定消去）就是直接拿 `by_contra` 來用：

```lean
theorem dne {p : Prop} (h : ¬ ¬ p) : p := by
  refine by_contra fun hn => h ?_
  exact fun hp => hn hp
```

`refine` 讓你先寫出證明的「骨架」，留下 `?_` 當作待填的洞；這裡的洞是 `¬p`，再用 `fun hp => hn hp` 填上（其實就是 `hn` 本身）。

### 定理：`Minilib.not_forall`

- **Lean 敘述**：

```lean
theorem not_forall {α : Sort u} {p : α → Prop} :
    ¬ (∀ x, p x) ↔ ∃ x, ¬ p x :=
```

- **白話翻譯**：
  - `{α : Sort u}`：任意一個型別（論域），例如實數、自然數。
  - `{p : α → Prop}`：一個「關於 α 中元素的性質」，例如 `p x` 表示「x > 0」。
  - 結論：「**不是**所有 x 都滿足 p」若且唯若「**存在**某個 x 不滿足 p」。
  - 一句話：**全稱的否定就是存在一個反例。** 這是寫數學證明時天天在用的轉換（例如否定「數列收斂」的定義）。

- **證明思路**：
  - （⇐，容易）如果有一個 `x` 使 `¬p x`，而又假設所有 `x` 都滿足 `p`，那 `p x` 和 `¬p x` 矛盾。
  - （⇒，需要排中律）用 `em` 問：「到底存不存在反例？」
    - 存在：直接完成。
    - 不存在：那對每個 x，`¬p x` 都會導致「存在反例」，與「不存在反例」矛盾，所以由雙重否定消去得到 `p x`。於是所有 x 都滿足 p，與假設 `¬∀x, p x` 矛盾。

- **Lean 證明逐段解說**：

```lean
  ⟨fun h => by
    cases em (∃ x, ¬ p x) with
    | inl hex => exact hex
    | inr hnex =>
      exact absurd (fun x => dne fun hnp => hnex ⟨x, hnp⟩) h,
   fun ⟨x, hnp⟩ hall => hnp (hall x)⟩
```

  - 整個證明是 `⟨⇒ 方向, ⇐ 方向⟩`：在 Lean 中 `↔` 的證明就是一對函式，用**匿名建構子** `⟨_, _⟩` 打包（見第 1 章）。
  - ⇒ 方向 `fun h => by …`：`h : ¬∀ x, p x`。
    - `cases em (∃ x, ¬ p x)`：對「存在反例」這個命題使用排中律。
    - `inl hex`：存在反例，直接交出。
    - `inr hnex`：`hnex : ¬∃ x, ¬p x`。接著造出 `fun x => dne fun hnp => hnex ⟨x, hnp⟩`，它的型別是 `∀ x, p x`：對每個 `x`，若 `hnp : ¬p x`，則 `⟨x, hnp⟩` 就是一個反例，餵給 `hnex` 得到矛盾；所以 `¬¬p x`，再用 `dne` 得到 `p x`。最後 `absurd (這個 ∀ 的證明) h` 從矛盾推出目標。
  - ⇐ 方向 `fun ⟨x, hnp⟩ hall => hnp (hall x)`：
    - `fun ⟨x, hnp⟩ …` 是在參數位置直接**拆開**存在量詞的證明：取出見證 `x` 和 `hnp : ¬p x`。
    - `hall : ∀ x, p x`，所以 `hall x : p x`，與 `hnp` 合起來得到 `False`。

### 定理：`Minilib.russell`

- **Lean 敘述**：

```lean
theorem russell {α : Type} (r : α → α → Prop) : ¬ ∃ s, ∀ x, r x s ↔ ¬ r x x := by
```

- **白話翻譯**：
  - `{α : Type}`：任意一個型別（想成「所有東西」的範圍）。
  - `(r : α → α → Prop)`：任意一個二元關係。如果想成集合論，`r x s` 就是「x ∈ s」；想成理髮師，`r x s` 是「s 幫 x 刮鬍子」。
  - 結論：**不存在** `s`，使得對所有 `x`，「`r x s`」⇔「`¬ r x x`」。
  - 一句話：沒有任何「恰好收納所有不收納自己的東西」的東西。

- **證明思路**：假設真有這樣的 `s`，把 `x` 取成 `s` 自己，得到 `r s s ⇔ ¬r s s`。
  1. 若 `r s s`，由 ⇒ 方向得 `¬r s s`，矛盾；所以 `¬r s s`。
  2. 但由 ⇐ 方向，`¬r s s` 又推出 `r s s`。
  3. 兩者矛盾。

  注意這個論證**完全沒用到排中律**（原始碼註解特別強調這點）：第 1 步不是「分情況」，而是直接證出 `¬r s s`。

- **Lean 證明逐段解說**：

```lean
  intro ⟨s, hs⟩
  have h := hs s
  have hn : ¬ r s s := fun hr => h.mp hr hr
  exact hn (h.mpr hn)
```

  - `intro ⟨s, hs⟩`：目標是 `¬∃ …`，也就是 `(∃ …) → False`；`intro` 引入假設，同時用 `⟨s, hs⟩` 拆開，得到見證 `s` 和 `hs : ∀ x, r x s ↔ ¬r x x`。
  - `have h := hs s`：把 `x` 代成 `s`，`h : r s s ↔ ¬r s s`。
  - `have hn : ¬ r s s := fun hr => h.mp hr hr`：`h.mp` 是 `↔` 的「⇒」方向（mp = modus ponens），`h.mp hr : ¬r s s`，再餵入 `hr` 得到 `False`。對應紙筆第 1 步。
  - `exact hn (h.mpr hn)`：`h.mpr` 是「⇐」方向，`h.mpr hn : r s s`，與 `hn` 合起來得 `False`。對應第 2、3 步。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `dne` | `¬¬p → p`（雙重否定消去） | 用 `by_contra`，見上文 |
| `not_not` | `¬¬p ↔ p` | ⇒ 用 `dne`，⇐ 直接 `fun h hn => hn h` |
| `imp_refl` | `p → p` | 就是恆等函式 `id` |
| `imp_trans` | `(p→q) → (q→r) → (p→r)` | 函式合成 `fun hp => h2 (h1 hp)` |
| `and_comm`、`and_assoc` | `∧` 的交換律、結合律 | 用 `.left`/`.right` 取出分量再重新打包 |
| `or_comm` | `∨` 的交換律 | 兩個方向都是 core 的 `Or.symm` |
| `or_assoc` | `∨` 的結合律 | 巢狀 `cases … with \| inl \| inr` 分情況 |
| `demorgan_or` | `¬(p∨q) ↔ ¬p ∧ ¬q` | 直覺主義可證，分情況即可 |
| `demorgan_and` | `¬(p∧q) ↔ ¬p ∨ ¬q` | ⇒ 方向對 `¬p` 用 `em`，在「`¬¬p`」情況用 `dne` 取回 `p` |
| `contraposition` | `(p→q) → (¬q → ¬p)`（逆否） | `fun hnq hp => hnq (h hp)` |
| `not_imp` | `¬(p→q) ↔ p ∧ ¬q` | `p` 用 `dne` 得到（若 `¬p` 則 `p→q` 空真成立，矛盾）；`¬q` 因為若 `q` 則 `p→q` 成立 |
| `not_false_iff_true` | `(¬p → False) ↔ p` | ⇒ 就是 `by_contra` |
| `forall_and_distrib` | `(∀x, p x ∧ q x) ↔ (∀x, p x) ∧ (∀x, q x)` | 逐點取分量 |
| `and_or_distrib_left` | `p ∧ (q∨r) ↔ (p∧q) ∨ (p∧r)` | ⇒ 方向對 `q` 用 `em`，用 `Or.resolve_left` 取出 `r` |
| `or_and_distrib_left` | `p ∨ (q∧r) ↔ (p∨q) ∧ (p∨r)` | ⇐ 方向對 `p` 用 `em` |
| `exists_or_distrib` | `(∃x, p x ∨ q x) ↔ (∃x, p x) ∨ (∃x, q x)` | `Exists.elim` 拆開見證，再分情況 |
| `succ_ne_zero` | Peano 第三公理：`n + 1 ≠ 0` | 直接引用 core 的 `Nat.succ_ne_zero` |
| `peano_induction` | 數學歸納法：`P 0` 且 `P n → P (n+1)` 則 `∀ n, P n` | 直接用 `Nat` 的遞迴原理 `Nat.rec` |

關於 Peano 公理：`Nat` 在 Lean core 中定義為**歸納型別**（`zero` 和 `succ n` 兩種建構子），「後繼不為零」和「歸納法」都是 Lean 核心（kernel）自動保證的，所以**不需要額外公理**（`doc/axioms.md` 也特別註明了這點）。

## 本章值得注意的 Lean 寫法

- **`axiom`**：宣告不需證明的命題。可以用 `#print axioms 定理名` 查一個定理最終依賴哪些公理；如果清單裡出現 `Minilib.em`，就表示它用到了經典邏輯。
- **`cases h with | inl hp => … | inr hq => …`**：對 `∨` 分情況。`inl`/`inr` 是 `Or` 的兩個建構子名稱（left/right injection）。
- **`absurd`**：`absurd : a → ¬a → b`，從矛盾推出任意結論。
- **`h.left` / `h.right`**：從 `h : p ∧ q` 取出 `p` 或 `q`（也可以寫 `h.1`/`h.2`）。
- **`h.mp` / `h.mpr`**：從 `h : p ↔ q` 取出 `p → q`（mp）或 `q → p`（mpr）。
- **`Or.symm`、`Or.inl`、`Or.inr`**：交換 `∨` 兩邊；從左／右邊的證明造出 `∨` 的證明。
- **`h.elim f g`**（`Or.elim`）：從 `h : p ∨ q`、`f : p → c`、`g : q → c` 得到 `c`。在 `and_or_distrib_left` 裡寫成 `(em q).elim (fun hq => …) (fun hnq => …)`，是「用排中律分情況」的**項模式**（term mode，不進 `by`）寫法。
- **`Or.resolve_left`**：`h.resolve_left hnq` 的意思是「`h : q ∨ r`，又知道 `¬q`，所以 `r`」。
- **`Exists.elim`**：`Exists.elim hx fun x hp => …` 把 `∃` 的證明拆成見證 `x` 和性質 `hp`。也可以用 `fun ⟨x, hp⟩ => …` 或 `intro ⟨x, hp⟩` 直接拆。
- **`refine … ?_`**：寫出一個留有洞 `?_` 的證明，洞變成新的目標，之後再補。
- **`have h : 型別 := 證明`**：在項模式或 tactic 模式中建立中間結果（`not_imp` 在項模式裡連用兩個 `have`）。
- **項模式 vs. tactic 模式**：本章許多定理直接寫出證明項（`⟨fun h => …, fun h => …⟩`），有些在中間切進 `by` 使用 tactic。兩種可以混用（見第 1 章）。
- **`Nat.rec`**：`Nat` 的遞迴原理（recursor），本身就是數學歸納法。

## 小結

本章引入全庫邏輯層唯一的公理 `em`，並由它建立反證法 `by_contra`、雙重否定消去 `dne` 與 `not_forall` 等經典邏輯工具；其餘邏輯恆等式都是直覺主義可證的定理。Russell 悖論則示範了一個不需排中律、純粹用 `↔` 拆解的漂亮論證。直接 `import Minilib.Logic` 的是第 3 章（`Algebra`）、第 7 章（`NumberTheory`）、第 11 章（`Set`），而透過它們，全書每一章最終都建立在本章之上。
