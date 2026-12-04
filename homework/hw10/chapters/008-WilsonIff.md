# 第 8 章　WilsonIff：Wilson 定理的逆與質數判別法

> 原始檔：`Minilib/WilsonIff.lean`（約 36 行）　依賴：`NumberTheory`（第 7 章）　新增公理：無

## 本章重點

第 7 章證明了 **Wilson 定理**：`p` 是質數 ⇒ `p ∣ (p − 1)! + 1`。這一章證明它的**逆命題**：若 `n ≥ 2` 且 `n ∣ (n − 1)! + 1`，則 `n` 是質數（`prime_of_wilson`）。兩者合起來得到一個完全的**質數判別法**（`wilson_iff`）：

```
n ≥ 2 時，  n 是質數  ⇔  n ∣ (n − 1)! + 1
```

這是一個很短的模組（兩個定理），但數學上很漂亮：它把「質數」這個概念完全用階乘刻畫出來。（實務上這不是好用的判別法，因為階乘長得太快；它的價值在理論上。）

## 數學背景

**逆命題的紙筆證明**：假設 `n ∣ (n − 1)! + 1`，要證 `n` 是質數，也就是 `n` 的每個因數 `d` 都是 `1` 或 `n`。

取 `n` 的任一因數 `d`。如果 `d = n` 就沒事。否則 `1 ≤ d < n`，也就是 `d ≤ n − 1`，所以 `d` 是 `1, 2, …, n − 1` 之一，`d ∣ (n − 1)!`。另一方面，`d ∣ n` 且 `n ∣ (n − 1)! + 1`，所以 `d ∣ (n − 1)! + 1`。`d` 同時整除 `(n − 1)!` 和 `(n − 1)! + 1`，就整除它們的差 `1`，所以 `d = 1`。

小例子：`n = 6` 不是質數。`5! + 1 = 121 = 6·20 + 1`，確實不被 6 整除。因數 `d = 2` 整除 `5! = 120`，所以不可能整除 `121`。

這個論證和第 7 章「質數有無限多個」（`exists_prime_gt`）的核心步驟幾乎一樣：「整除 `m` 又整除 `m + 1` ⇒ 整除 1」。

## 定義與符號

本章沒有新定義，沿用第 7 章（`NumberTheory`）的 `Prime`（質數）與 `fact`（階乘）。注意本章的定理是放在 `namespace NumberTheory` 裡的，所以完整名稱是 `Minilib.NumberTheory.prime_of_wilson`，和第 7 章的 `wilson` 在同一個命名空間（namespace，名稱的「資料夾」）。

## 招牌定理精講

### 定理：`Minilib.NumberTheory.prime_of_wilson`

- **Lean 敘述**：

```lean
theorem prime_of_wilson {n : Nat} (hn : 2 ≤ n) (h : (fact (n - 1) + 1) % n = 0) : Prime n := by
```

- **白話翻譯**：`n` 是自然數，`hn` 說 `n ≥ 2`，`h` 說 `(n − 1)! + 1` 除以 `n` 餘 0（即 `n ∣ (n − 1)! + 1`）。結論：`n` 是質數。

- **證明思路**：照上面的紙筆證明——對 `n` 的每個因數 `d`，若 `d ≠ n` 則 `d ∣ (n−1)!` 且 `d ∣ (n−1)! + 1`，因此 `d ∣ 1`，`d = 1`。

- **Lean 證明逐段解說**：

```lean
  refine ⟨hn, fun d hd => ?_⟩
```

`Prime n` 的定義是 `2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n`（第 7 章）。`refine ⟨hn, …⟩` 說：前半用 `hn`；後半是「對每個 `d`，假設 `hd : d ∣ n`，要證 `d = 1 ∨ d = n`」，留成洞 `?_`。

```lean
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun e => by subst e; simp at hd; omega)
  have hdn := Nat.le_of_dvd (by omega) hd
```

- `hd1`：`d ≥ 1`。用反證：若 `d = 0`（`e : d = 0`），`subst e` 把 `d` 換成 0，`hd` 變成 `0 ∣ n`；`simp at hd` 把它化簡成 `n = 0`（0 只整除 0），再和 `n ≥ 2` 矛盾，`omega` 收尾。
- `hdn`：`d ≤ n`。core 的 `Nat.le_of_dvd`：`0 < n` 且 `d ∣ n` ⇒ `d ≤ n`。

```lean
  by_cases e : d = n
  · exact Or.inr e
  · left
    have h1 : d ∣ fact (n - 1) := dvd_fact hd1 (by omega)
    have h2 : d ∣ fact (n - 1) + 1 := Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero h)
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).mp h2)
```

- `by_cases e : d = n`：分 `d = n` 和 `d ≠ n` 兩種情況。
- `d = n`：要證的是 `d = 1 ∨ d = n`，用右邊 `Or.inr e`。
- `d ≠ n`：`left` 表示「我要證 `∨` 的左邊 `d = 1`」。
  - `h1`：此時 `1 ≤ d ≤ n − 1`（`omega` 從 `hdn` 和 `e` 推出），用第 7 章的 `dvd_fact` 得 `d ∣ (n − 1)!`。
  - `h2`：`Nat.dvd_of_mod_eq_zero h` 把「餘數是 0」轉成 `n ∣ (n − 1)! + 1`，再用整除的遞移性 `Nat.dvd_trans`（`d ∣ n`、`n ∣ X` ⇒ `d ∣ X`）。
  - 最後：`Nat.dvd_add_right h1` 是「已知 `d ∣ (n−1)!`，則 `d ∣ (n−1)! + 1 ↔ d ∣ 1`」，`.mp` 取正方向得 `d ∣ 1`，`Nat.eq_one_of_dvd_one` 得 `d = 1`。

### 定理：`Minilib.NumberTheory.wilson_iff`

- **Lean 敘述**：

```lean
theorem wilson_iff {n : Nat} (hn : 2 ≤ n) : Prime n ↔ (fact (n - 1) + 1) % n = 0 :=
  ⟨wilson, prime_of_wilson hn⟩
```

- **白話翻譯**：當 `n ≥ 2` 時，`n` 是質數若且唯若 `(n − 1)! + 1` 被 `n` 整除。

- **證明思路**：「若且唯若」就是兩個方向：「⇒」是第 7 章的 Wilson 定理，「⇐」是上面的 `prime_of_wilson`。

- **Lean 證明逐段解說**：`A ↔ B` 的證明可以用角括號 `⟨正方向, 反方向⟩` 直接組出來（`Iff.intro` 的簡寫）。正方向 `wilson` 的型別剛好是 `Prime n → (fact (n - 1) + 1) % n = 0`（它的 `{p}` 是隱式參數，Lean 自動填 `n`）；反方向 `prime_of_wilson hn` 先餵入 `hn`，剩下的型別是 `(fact (n - 1) + 1) % n = 0 → Prime n`。整個證明不需要 `by`，是一個直接寫出來的**證明項**（proof term）。

## 其他定理一覽

本章只有上面兩個定理，沒有其他輔助引理。

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `prime_of_wilson` | `n ≥ 2`、`n ∣ (n−1)! + 1` ⇒ `n` 是質數 | 每個真因數同時整除 `(n−1)!` 與 `(n−1)! + 1`，故為 1 |
| `wilson_iff` | `n ≥ 2` 時：`n` 是質數 ⇔ `n ∣ (n−1)! + 1` | 第 7 章 `wilson` 與 `prime_of_wilson` 組合 |

## 本章值得注意的 Lean 寫法

- **`refine ⟨hn, fun d hd => ?_⟩`**：用匿名建構子（角括號）一次填好「且」的兩邊，未完成的部分留 `?_` 讓後面的 tactic 繼續證。`fun d hd => ?_` 對應「對所有 `d`，假設 `d ∣ n`」。
- **`by_cases e : d = n`**：二分法分情況，產生兩個子目標，一個多了假設 `e : d = n`，另一個多了 `e : ¬ d = n`。兩個子目標分別用 `·` 開頭的區塊處理。
- **`left` / `right`**：目標是 `A ∨ B` 時，選擇要證左邊或右邊；`Or.inr e` 則是直接寫出「右邊成立」的證明項。
- **`simp at hd`**：在假設上化簡。這裡 `0 ∣ n` 被 core 的 simp 規則化成 `n = 0`。
- **`⟨wilson, prime_of_wilson hn⟩` 證明 `↔`**：不進入 tactic 模式，直接用證明項；這展示了「定理就是函式」——`wilson` 被當成一個從 `Prime n` 的證明到另一個證明的函式。

## 小結

本章只用兩個定理就把 Wilson 定理升級成「質數的完全刻畫」：`n ≥ 2` 時，`n` 是質數 ⇔ `n ∣ (n − 1)! + 1`。證明的關鍵是第 7 章的 `dvd_fact` 與「整除相鄰兩數 ⇒ 整除 1」的小技巧。目前沒有其他模組 `import Minilib.WilsonIff`，它是數論部分的一個「終點」結果。
