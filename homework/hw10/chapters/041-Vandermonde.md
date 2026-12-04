# 第 41 章　Vandermonde：Vandermonde 恆等式

> 原始檔：`Minilib/Vandermonde.lean`（約 58 行）　依賴：`ChooseIdent`（第 22 章）　新增公理：無

## 本章重點

這一章只證明一個招牌定理：**Vandermonde 恆等式**（Vandermonde's identity）

`Σ_{k=0}^{r} C(m, k) · C(n, r − k) = C(m + n, r)`

其中 `C(n, k)` 是二項式係數（從 `n` 個東西選 `k` 個的方法數）。證明方法是對 `m` 做數學歸納，每一步只用到 Pascal 法則 `C(m+1, k+1) = C(m, k) + C(m, k+1)`。另外順手補了三個自然數有限和 `sumN` 的小工具（`sumN_add`、`sumN_congr`、`sumN_zero`）。下一章（`CentralBinom`）會用本章結果推出 `Σ C(n, k)² = C(2n, n)`。

## 數學背景

### 組合意義

想像有 `m` 個男生、`n` 個女生，要從這 `m + n` 人中選出 `r` 人組成委員會，方法數是 `C(m + n, r)`。另一種數法：按「選了幾個男生」分類——若選了 `k` 個男生，就要再從女生中選 `r − k` 個，方法數是 `C(m, k) · C(n, r − k)`。把 `k = 0, 1, …, r` 全部加起來，就得到同一個答案。這就是 Vandermonde 恆等式。

小例子：`m = 2, n = 2, r = 2`：

`C(2,0)C(2,2) + C(2,1)C(2,1) + C(2,2)C(2,0) = 1 + 4 + 1 = 6 = C(4, 2)`。

### 歸納證明（本章用的方法）

Lean 裡不容易直接講「分類計數」，所以改用代數歸納，對 `m` 歸納（而 `r` 可以任意）：

1. **`m = 0`**：`C(0, k)` 只有 `k = 0` 時是 1，其他是 0，所以左邊只剩 `C(n, r)`，等於右邊 `C(0 + n, r)`。
2. **`m + 1`，`r = 0`**：左邊只有一項 `C(m+1, 0) C(n, 0) = 1`，右邊 `C(m+1+n, 0) = 1`。
3. **`m + 1`，`r + 1`**：把左邊的 `k = 0` 項拆出來，其餘 `k = j + 1` 的項用 Pascal 法則
   `C(m+1, j+1) = C(m, j) + C(m, j+1)`
   拆成兩個和：
   - 一個是 `Σ_j C(m, j) C(n, r − j)`，由歸納假設等於 `C(m + n, r)`；
   - 另一個（加回 `k = 0` 項）是 `Σ_k C(m, k) C(n, r + 1 − k)`，由歸納假設等於 `C(m + n, r + 1)`。

   兩者相加，再用一次 Pascal 法則就是 `C(m + n + 1, r + 1)`。

注意歸納假設要對**所有** `r` 都成立（因為第 3 步同時用到 `r` 和 `r + 1`），所以定理寫成 `∀ m r, …`，對 `m` 遞迴時 `r` 仍是任意的。

## 定義與符號

本章沒有新定義，沿用：

- 第 6 章（`Binomial`）的二項式係數，以 Pascal 三角形遞迴定義：

```lean
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)
```

- 第 22 章（`ChooseIdent`）的自然數有限和 `sumN f n = f 0 + ⋯ + f (n − 1)`，以及首項拆出引理 `sumN_shift`：`sumN f (m + 1) = f 0 + sumN (fun j => f (j + 1)) m`。

注意 `r − k` 是**自然數減法**：若 `k > r` 結果會是 0（截斷減法）。不過本定理的求和範圍是 `k < r + 1`，也就是 `k ≤ r`，所以 `r − k` 都是正常的減法。

本章補充的三個 `sumN` 工具：

```lean
theorem sumN_add (f g : Nat → Nat) : ∀ m, sumN (fun j => f j + g j) m = sumN f m + sumN g m
theorem sumN_congr {f g : Nat → Nat} {m : Nat} (h : ∀ j, j < m → f j = g j) : sumN f m = sumN g m := by
theorem sumN_zero : ∀ m, sumN (fun _ => 0) m = 0
```

- `sumN_add`：和可以拆開，`Σ (f + g) = Σ f + Σ g`。
- `sumN_congr`：只要在求和範圍內（`j < m`）逐項相等，兩個和就相等。
- `sumN_zero`：全部是 0 的和是 0。

## 招牌定理精講

### 定理：`Binomial.vandermonde`

- **Lean 敘述**：

```lean
/-- **Vandermonde 恆等式**。 -/
theorem vandermonde (n : Nat) : ∀ m r,
    sumN (fun k => choose m k * choose n (r - k)) (r + 1) = choose (m + n) r
```

- **白話翻譯**：固定 `n`；對所有自然數 `m`、`r`，把 `k = 0, 1, …, r` 的 `C(m, k) · C(n, r − k)` 加起來（`sumN … (r + 1)` 表示加 `r + 1` 項），結果等於 `C(m + n, r)`。
- **證明思路**：見「數學背景」的三種情況，用**模式匹配遞迴**（pattern matching recursion）對 `m`、`r` 同時分情況，在第三種情況呼叫自己兩次（`vandermonde n m r` 和 `vandermonde n m (r + 1)`）當作歸納假設。
- **Lean 證明逐段解說**：

**情況一：`m = 0`。**

```lean
  | 0, r => by
    rw [sumN_shift]
    have : sumN (fun j => choose 0 (j + 1) * choose n (r - (j + 1))) r = 0 := by
      rw [sumN_congr (g := fun _ => 0) (fun j _ => by show 0 * _ = 0; rw [Nat.zero_mul])]
      exact sumN_zero r
    rw [this, choose_zero_right, Nat.one_mul, Nat.sub_zero, Nat.zero_add, Nat.add_zero]
```

- `rw [sumN_shift]`：把 `k = 0` 那一項拆出來，左邊變成 `C(0,0)·C(n, r−0) + Σ_j C(0, j+1)·C(n, r−(j+1))`。
- `have : … = 0`：剩下的和每一項都是 `C(0, j+1) · … = 0 · …`。這裡 `show 0 * _ = 0` 能成功，是因為依 `choose` 的定義，`choose 0 (j + 1)` 在定義上**就是** `0`。用 `sumN_congr` 把每一項換成 0，再用 `sumN_zero`。
- 最後一連串 `rw` 整理：`C(0,0) = 1`、`1 · x = x`、`r − 0 = r`、`0 + n = n`、`x + 0 = x`，兩邊相同。

**情況二：`m + 1`，`r = 0`。**

```lean
  | m + 1, 0 => by
    show 0 + choose (m + 1) 0 * choose n (0 - 0) = choose (m + 1 + n) 0
    rw [choose_zero_right, choose_zero_right, choose_zero_right]
```

`sumN … 1` 依定義展開就是 `0 + (第 0 項)`，用 `show` 直接把目標寫成這個樣子。三次 `choose_zero_right`（`C(x, 0) = 1`）分別處理 `choose (m + 1) 0`、`choose n (0 - 0)`（`0 - 0` 計算後就是 `0`）、`choose (m + 1 + n) 0`，把它們都換成 1。目標大致變成 `0 + 1 * 1 = 1`，`rw` 結束時會自動嘗試 `rfl` 收尾。

**情況三：`m + 1`，`r + 1`（主要情況）。**

```lean
  | m + 1, r + 1 => by
    rw [sumN_shift, show m + 1 + n = m + n + 1 by omega, choose_succ_succ,
      ← vandermonde n m r, ← vandermonde n m (r + 1), sumN_shift (fun k => choose m k * choose n (r + 1 - k))]
```

這一行 `rw` 依序做了：

1. `sumN_shift`：把左邊的 `k = 0` 項拆出來。
2. `show m + 1 + n = m + n + 1 by omega`：調整右邊的寫法，讓它符合 Pascal 法則的形狀。
3. `choose_succ_succ`：右邊 `C(m + n + 1, r + 1)` 拆成 `C(m + n, r) + C(m + n, r + 1)`。
4. `← vandermonde n m r`、`← vandermonde n m (r + 1)`：**由右往左**使用歸納假設（`←` 的意思），把 `C(m + n, r)` 與 `C(m + n, r + 1)` 換回對應的和式。這兩次遞迴呼叫的第一個參數都是 `m`（比 `m + 1` 小），所以 Lean 接受這個遞迴會結束。
5. 再對 `C(m + n, r + 1)` 換回來的和式用 `sumN_shift`，拆出它的 `k = 0` 項。

```lean
    have e : (fun j => choose (m + 1) (j + 1) * choose n (r + 1 - (j + 1)))
        = fun j => choose m j * choose n (r - j) + choose m (j + 1) * choose n (r + 1 - (j + 1)) := by
      funext j; rw [choose_succ_succ, Nat.add_mul, show r + 1 - (j + 1) = r - j by omega]
```

`e` 是對每一項用 Pascal 法則：`C(m+1, j+1)·C(n, r−j) = C(m, j)·C(n, r−j) + C(m, j+1)·C(n, r−j)`。`funext j` 把「函式相等」轉成「每一點相等」；`Nat.add_mul` 是分配律 `(a + b)c = ac + bc`；最後用 `omega` 證明 `r + 1 − (j + 1) = r − j`。

```lean
    rw [e, sumN_add, choose_zero_right, choose_zero_right]
    omega
```

用 `e` 改寫後 `sumN_add` 把和拆成兩個。現在目標大致是：

`1·C(n, r+1−0) + (A + B) = A + (1·C(n, r+1−0) + B)`

其中 `A`、`B` 是兩個和式。這只是加法的交換、結合，`omega` 把 `A`、`B` 這些複雜式子當成不透明的變數，就能直接解決。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `sumN_add` | `Σ (f j + g j) = Σ f j + Σ g j` | 對 `m` 模式匹配遞迴，最後 `omega` |
| `sumN_congr` | 求和範圍內逐項相等 ⇒ 和相等 | 對 `m` 歸納 |
| `sumN_zero` | `Σ 0 = 0` | 對 `m` 模式匹配遞迴 |

## 本章值得注意的 Lean 寫法

- **用模式匹配寫歸納證明**：`theorem vandermonde (n : Nat) : ∀ m r, … | 0, r => … | m + 1, 0 => … | m + 1, r + 1 => …`。定理寫成 `∀ m r` 之後，直接在 `:` 後面列出各種情況，就像遞迴函式一樣；證明中呼叫 `vandermonde n m r` 就是使用歸納假設。Lean 會自動檢查遞迴參數變小（這裡 `m + 1` 變成 `m`），保證證明不是循環論證。
- **`rw [← h]`**：由右往左改寫——把 `h` 右邊的式子換成左邊。
- **`show … by omega` 放在 `rw` 列表裡**：`rw [show m + 1 + n = m + n + 1 by omega]` 是「當場證一個小等式並拿來改寫」的常見寫法。
- **`sumN_congr (g := fun _ => 0) …`**：具名參數指定要換成的函式。
- **`omega` 處理含乘法的式子**：`omega` 只懂線性算術，但它會把 `choose n (r + 1 - 0)`、`sumN …` 這類它不認識的式子當成原子（變數），所以只要剩下的是加法重排，它仍然能證。

## 小結

Vandermonde 恆等式以「對 `m` 歸納 + Pascal 法則」證明，關鍵是歸納假設要對所有 `r` 成立，才能在一步之內同時使用 `r` 與 `r + 1` 兩個情況。下一章第 42 章（`CentralBinom`）直接把它特化成 `m = n = r`，得到 `Σ C(n, k)² = C(2n, n)`。
