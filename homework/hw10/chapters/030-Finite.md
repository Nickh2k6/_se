# 第 30 章　Finite：鴿籠原理

> 原始檔：`Minilib/Finite.lean`（約 76 行）　依賴：`Function`（第 28 章）　新增公理：無（碰撞形式用到第 2 章的排中律）

## 本章重點

這一章證明有限計數中最重要的工具——**鴿籠原理**（pigeonhole principle）：`n` 隻鴿子要住進 `m` 個籠子，而且每籠最多一隻，就必須 `n ≤ m`。本章給出三種形式：自然數版 `pigeonhole_nat`（把 `[0, n)` 單射送進 `[0, m)` ⇒ `n ≤ m`）、`Fin` 版 `Fin.le_of_injective`，以及最常用的「碰撞形式」`pigeonhole`（`m < n` 時一定有兩隻鴿子擠在同一籠）。核心證明是對籠子數歸納：拿掉最後一隻鴿子佔的籠子，把上面的籠子往下挪一格。下一章（第 31 章 `TwoSquares`）的 Thue 引理和第 38 章（`GroupOrder`）都會用到它。

## 數學背景

### 鴿籠原理

日常版本：13 個人裡一定有兩人同月出生（12 個月是籠子、13 人是鴿子）。

數學上把它寫成函式：鴿子編號 `0, 1, …, n−1`，籠子編號 `0, 1, …, m−1`，函式 `f` 告訴我們鴿子 `i` 住在籠子 `f(i)`。「每籠最多一隻」就是 `f` **單射**（不同鴿子住不同籠子，第 28 章）。鴿籠原理說：

> 若 `f : {0,…,n−1} → {0,…,m−1}` 是單射，則 `n ≤ m`。

等價的「碰撞形式」：若 `m < n`，則一定有兩個不同的 `i ≠ j` 使 `f(i) = f(j)`。

### 紙筆證明（對籠子數歸納）

- 沒有籠子（`m = 0`）：若有任何鴿子（`n ≥ 1`），鴿子 0 沒地方住，矛盾；所以 `n = 0`。
- 沒有鴿子（`n = 0`）：`0 ≤ m` 顯然成立。
- 一般情況：有 `k + 1` 隻鴿子、`m + 1` 個籠子。最後一隻鴿子 `k` 住在籠子 `c = f(k)`。
  1. 其他鴿子 `0, …, k−1` 都不住在 `c`（因為單射）。
  2. 把籠子 `c` 拆掉，`c` 以上的籠子編號都減 1，籠子變成 `0, …, m−1` 共 `m` 個。新的住址是
     `g(i) = f(i)`（若 `f(i) < c`），否則 `g(i) = f(i) − 1`。
  3. 前 `k` 隻鴿子在 `g` 下仍住在 `[0, m)` 而且互不相同。
  4. 由歸納假設 `k ≤ m`，所以 `k + 1 ≤ m + 1`。

舉例：`f = (0 ↦ 3, 1 ↦ 0, 2 ↦ 1)`，最後一隻鴿子 2 住籠子 `c = 1`。新住址 `g(0) = 3 − 1 = 2`、`g(1) = 0`，仍不相撞。

## 定義與符號

本章沒有新定義，沿用 Lean core 的 `Function.Injective`（第 28 章）以及 `Fin n`。

**`Fin n`** 是 Lean core 內建的型別，代表「小於 `n` 的自然數」，也就是集合 `{0, 1, …, n−1}`。它的每個元素是一個結構，有兩個欄位：

- `.val`：那個自然數本身；
- `.isLt`：證明 `.val < n`。

寫法 `⟨i, h⟩` 表示用自然數 `i` 和證明 `h : i < n` 組出一個 `Fin n` 的元素。`Fin n → Fin m` 就是「從 `n` 個東西送到 `m` 個東西」的函式，很適合描述鴿籠。

## 招牌定理精講

### 定理：`Minilib.pigeonhole_nat`

- **Lean 敘述**：

```lean
theorem pigeonhole_nat : ∀ (m n : Nat) (f : Nat → Nat), (∀ i, i < n → f i < m) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → n ≤ m
```

- **白話翻譯**：對任意自然數 `m`（籠子數）、`n`（鴿子數）、函式 `f : ℕ → ℕ`（住址），若
  - 每隻鴿子 `i < n` 都住在某個籠子 `f i < m`（第一個前提，「送進 `[0, m)`」）；
  - 鴿子 `i, j < n` 住同一籠就是同一隻（第二個前提，「在 `[0, n)` 上單射」）；

  那麼 **`n ≤ m`**。

  這裡用 `ℕ → ℕ` 搭配「只看 `i < n` 的部分」，而不是直接用 `Fin`，是為了讓歸納時好處理（不用在不同的 `Fin` 型別之間轉換）。

- **證明思路**：就是上面「對籠子數歸納」的四步。

- **Lean 證明逐段解說**：這個定理用**模式比對**（pattern matching）的方式寫，對 `m`、`n` 同時分情況，並在最後一種情況遞迴呼叫自己——這就是 Lean 裡的歸納證明。

```lean
  | 0, 0, _, _, _ => Nat.le_refl 0
  | 0, _ + 1, f, hf, _ => absurd (hf 0 (Nat.succ_pos _)) (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _ => Nat.zero_le _
```

三個基礎情況：
- `m = 0, n = 0`：`0 ≤ 0`。
- `m = 0, n ≥ 1`：`hf 0 …` 說鴿子 0 住在 `f 0 < 0`，但沒有自然數小於 0（`Nat.not_lt_zero`），`absurd` 從矛盾推出任何結論。
- `m ≥ 1, n = 0`：`0 ≤ m`（`Nat.zero_le`）。

```lean
  | m + 1, k + 1, f, hf, hinj => by
    -- 拿掉最後一隻鴿子的籠子 `c`，其上的籠子往下挪一格
    let c := f k
    let g := fun i => if f i < c then f i else f i - 1
```

一般情況：`m + 1` 個籠子、`k + 1` 隻鴿子。`c` 是最後一隻鴿子 `k` 的籠子，`g` 是重新編號後的住址（紙筆步驟 2）。

```lean
    have hne : ∀ i, i < k → f i ≠ c := fun i hi h =>
      absurd (hinj i k (by omega) (by omega) h) (by omega)
    have hc : c < m + 1 := hf k (by omega)
```

- `hne`（步驟 1）：若某個 `i < k` 有 `f i = c = f k`，單射給出 `i = k`，與 `i < k` 矛盾。三個 `by omega` 分別證明 `i < k + 1`、`k < k + 1`、`i ≠ k`。
- `hc`：`c` 是合法的籠子編號。

```lean
    have hg : ∀ i, i < k → g i < m := by
      intro i hi
      have h1 := hf i (by omega)
      have h2 := hne i hi
      show (if f i < c then f i else f i - 1) < m
      split <;> omega
```

步驟 3 的前半：新住址都在 `[0, m)`。`show` 把 `g i` 攤開成 `if`，`split` 拆成兩種情況（`f i < c` 或不是），配合 `h1 : f i < m + 1`、`h2 : f i ≠ c`、`hc : c < m + 1`，`omega` 都能算出結果：若 `f i < c ≤ m` 則 `f i < m`；若 `f i > c` 則 `f i − 1 < m`。

```lean
    have hginj : ∀ i j, i < k → j < k → g i = g j → i = j := by
      intro i j hi hj h
      have hi' := hne i hi
      have hj' := hne j hj
      apply hinj i j (by omega) (by omega)
      change (if f i < c then f i else f i - 1) = (if f j < c then f j else f j - 1) at h
      split at h <;> split at h <;> omega
```

步驟 3 的後半：新住址仍互不相同。`apply hinj i j …` 把目標 `i = j` 換成 `f i = f j`（只要證原住址相同，原本的單射就給出 `i = j`）。兩個 `if` 各拆兩種，共四種情況，每種 `omega` 都能從 `g i = g j` 推回 `f i = f j`（關鍵是 `f i ≠ c`、`f j ≠ c`，所以「一個在 `c` 下面、一個在 `c` 上面」時不可能減 1 後相等）。

```lean
    have := pigeonhole_nat m k g hg hginj
    omega
```

步驟 4：遞迴呼叫自己（歸納假設），得到 `k ≤ m`，`omega` 推出 `k + 1 ≤ m + 1`。Lean 會自動檢查這個遞迴「參數變小了」（`m + 1 → m`），所以一定會停止。

### 定理：`Minilib.pigeonhole`（碰撞形式）

- **Lean 敘述**：

```lean
theorem pigeonhole {n m : Nat} (f : Fin n → Fin m) (h : m < n) :
    ∃ i j, i ≠ j ∧ f i = f j :=
```

- **白話翻譯**：`f` 把 `n` 隻鴿子送進 `m` 個籠子，且 `m < n`（`h`）。結論：**存在兩隻不同的鴿子 `i ≠ j` 住在同一個籠子 `f i = f j`。**

- **證明思路**：反證。如果找不到這樣的 `i, j`，那 `f` 就是單射，由 `Fin.le_of_injective` 得 `n ≤ m`，和 `m < n` 矛盾。

- **Lean 證明逐段解說**：整個證明是一個證明項：

```lean
  by_contra fun hn =>
    absurd (Fin.le_of_injective f fun i j hij =>
      by_contra fun hne => hn ⟨i, j, hne, hij⟩) (Nat.not_le_of_gt h)
```

- 外層 `by_contra fun hn => …`（第 2 章的反證法）：假設 `hn`：「不存在 `i ≠ j` 且 `f i = f j`」，要推出矛盾。
- 中間證明 `f` 單射：對任意 `i j` 與 `hij : f i = f j`，要證 `i = j`。再用一次反證法：若 `hne : i ≠ j`，那 `⟨i, j, hne, hij⟩` 就是 `hn` 說不存在的東西，矛盾。
- 得到單射後 `Fin.le_of_injective f …` 給出 `n ≤ m`；而 `Nat.not_le_of_gt h` 說 `¬ (n ≤ m)`。`absurd` 把兩者合成矛盾。

這裡兩次用到反證法（底層是排中律 `em`），這就是檔頭說「碰撞形式用到排中律」的原因；前面的 `pigeonhole_nat` 則是完全構造性的。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `Fin.le_of_injective` | 若 `f : Fin n → Fin m` 是單射，則 `n ≤ m` | 把 `f` 延伸成 `ℕ → ℕ`：`i < n` 時取 `(f ⟨i, h⟩).val`，否則給 0；再套 `pigeonhole_nat`。 |
| `Fin.not_injective_succ` | 不存在 `Fin (n + 1) → Fin n` 的單射 | 若單射，`Fin.le_of_injective` 給 `n + 1 ≤ n`，與 `Nat.not_succ_le_self` 矛盾。 |

`Fin.le_of_injective` 的證明中值得一看的是「把 `Fin` 函式延伸成自然數函式」：

```lean
  let g := fun i => if h : i < n then (f ⟨i, h⟩).val else 0
```

`i < n` 時才能組出 `⟨i, h⟩ : Fin n` 丟給 `f`，所以必須用依賴型 `if h : …`（在分支中拿得到證明 `h`）。之後用 `simp only [hi, ↓reduceDIte]` 消掉 `if`；單射部分用 `Fin.ext`（`Fin` 元素的 `.val` 相等 ⇒ 元素相等）與 `Fin.val_eq_of_eq`（反方向）在兩種表示之間轉換。

## 本章值得注意的 Lean 寫法

- **用模式比對寫歸納證明**：`theorem pigeonhole_nat : ∀ (m n : Nat) …` 後面直接接 `| 0, 0, … => …`、`| m + 1, k + 1, … => …`，每一列處理一種情況，最後一列遞迴呼叫 `pigeonhole_nat m k …`。這和 Python 的遞迴函式很像，差別是 Lean 會檢查遞迴一定會結束。
- **`_` 與 `_ + 1` 模式**：`_` 表示「這個參數不用取名」；`_ + 1` 表示「這個自然數是某數加 1（也就是 ≥ 1）」。
- **`split <;> omega`、`split at h <;> split at h <;> omega`**：`split` 拆目標裡的 `if`，`split at h` 拆假設 `h` 裡的 `if`；`<;>` 把後面的指令套到每個分支上。
- **`show` 與 `change … at h`**：把目標（或假設 `h`）換成定義上相等、但形狀更明顯的寫法，好讓 `split` 看到 `if`。
- **`absurd h₁ h₂`**：有 `h₁ : p` 與 `h₂ : ¬p`，就能推出任何東西。
- **`(f ⟨i, h⟩).val`、`.isLt`**：`Fin` 元素的兩個欄位；`⟨i, h⟩` 是匿名建構子。
- **`↓reduceDIte`**：simp 的內建程序，條件已知時把依賴型 `if` 化簡掉。

## 小結

本章以「拿掉最後一隻鴿子的籠子、其上籠子下移一格」的歸納法證明了鴿籠原理，並推出 `Fin` 版、`n + 1 → n` 無單射版與碰撞形式。下一章第 31 章（`TwoSquares`）用碰撞形式證明 Thue 引理，第 38 章（`GroupOrder`）也 `import Minilib.Finite`，用它論證有限群中元素的冪次終究會重複。
