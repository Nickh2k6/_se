# 第 44 章　Catalan：Catalan 數是整數

> 原始檔：`Minilib/Catalan.lean`（約 47 行）　依賴：`BinomUnimodal`（第 43 章）　新增公理：無

## 本章重點

**Catalan 數**（Catalan numbers）`1, 1, 2, 5, 14, 42, …` 是組合數學裡最常見的數列之一，常見公式是

`Cₙ = C(2n, n) / (n + 1)`。

但這個公式裡有除法，「它一定是整數」並不明顯。本章換一個方向：先用**沒有除法**的式子 `Cₙ = C(2n, n) − C(2n, n + 1)` 定義 Catalan 數，再證明 **`catalan_mul`**：`(n + 1)·Cₙ = C(2n, n)`，於是立刻得到 **`succ_dvd_central`**：`(n + 1)` 整除 `C(2n, n)`。換句話說，「`C(2n, n)/(n+1)` 是整數」這件事被證明了。

## 數學背景

### Catalan 數是什麼

`Cₙ` 數的東西很多，例如：`n` 對括號能排成幾種合法的配對方式。`n = 3` 時有 `((()))`、`(()())`、`(())()`、`()(())`、`()()()` 共 5 種，所以 `C₃ = 5`。

驗證公式：`C(6, 3) = 20`，`20 / 4 = 5`；又 `C(6, 3) − C(6, 4) = 20 − 15 = 5`。兩種寫法一致。

### 為什麼兩種寫法一樣？

關鍵等式是：

`(n + 1)·C(2n, n + 1) = n·C(2n, n)`　（★）

有了（★），

`(n + 1)·[C(2n, n) − C(2n, n + 1)] = (n + 1)·C(2n, n) − n·C(2n, n) = C(2n, n)`。

（★）的證明要用兩次**吸收恆等式**（absorption identity，第 6 章的 `succ_mul_choose`）：

`(k + 1)·C(m + 1, k + 1) = (m + 1)·C(m, k)`

直覺：從 `m + 1` 人中選 `k + 1` 人組隊再選一位隊長，可以先選隊長（`m + 1` 種）再從其餘 `m` 人選 `k` 個隊員。

以 `n = j + 1`（也就是 `2n = 2j + 2`）來寫：

1. `(j + 2)·C(2j + 2, j + 2) = (2j + 2)·C(2j + 1, j + 1)`　（吸收，`k = j + 1`）
2. `C(2j + 1, j + 1) = C(2j + 1, j)`　（對稱性，`(2j+1) − j = j + 1`）
3. `(2j + 2)·C(2j + 1, j) = (j + 1)·C(2j + 2, j + 1)`　（吸收，`k = j`）

串起來就是（★）。`n = 0` 時兩邊都是 0。

### 自然數減法的小陷阱

Lean 的自然數減法是**截斷減法**：`a − b` 在 `a < b` 時等於 0。所以定義 `C(2n, n) − C(2n, n + 1)` 時，要確定 `C(2n, n + 1) ≤ C(2n, n)`，減法才有正常的意思。這正是上一章 `choose_le_central` 提供的。

## 定義與符號

```lean
/-- Catalan 數 `Cₙ = C(2n, n) − C(2n, n + 1)`。 -/
def catalan (n : Nat) : Nat := choose (n + n) n - choose (n + n) (n + 1)
```

`catalan n` 是一個自然數，定義成第 `2n` 列中間係數減掉它右邊鄰居。Lean 裡 `2n` 寫成 `n + n`。

整除符號 `a ∣ b`（注意是直立的 `∣`，不是鍵盤上的 `|`）在自然數上的意思是「存在 `c` 使 `b = a * c`」。

## 招牌定理精講

### 定理：`Binomial.succ_mul_choose_succ`

- **Lean 敘述**：

```lean
/-- `(n + 1)·C(2n, n + 1) = n·C(2n, n)`。 -/
theorem succ_mul_choose_succ : ∀ n, (n + 1) * choose (n + n) (n + 1) = n * choose (n + n) n
```

- **白話翻譯**：對所有自然數 `n`，`(n + 1)·C(2n, n + 1) = n·C(2n, n)`，也就是上面的（★）。
- **證明思路**：`n = 0` 直接計算；`n = j + 1` 用「吸收、對稱、吸收」三步。注意這裡雖然用模式匹配分情況，但 `j + 1` 分支**沒有**呼叫自己，所以其實不是歸納，只是分情況。
- **Lean 證明逐段解說**：

```lean
  | 0 => rfl
```

`n = 0`：左邊 `1·C(0, 1) = 0`，右邊 `0·C(0, 0) = 0`，可以直接計算，`rfl`。

```lean
  | j + 1 => by
    have h1 := succ_mul_choose (j + j + 1) (j + 1)
    have h2 := succ_mul_choose (j + j + 1) j
    have hs := choose_symm (n := j + j + 1) (k := j) (by omega)
    rw [show j + j + 1 - j = j + 1 by omega] at hs
```

- `h1`：吸收恆等式取 `m = 2j + 1`、`k = j + 1`：`(j+2)·C(2j+2, j+2) = (2j+2)·C(2j+1, j+1)`。
- `h2`：取 `k = j`：`(j+1)·C(2j+2, j+1) = (2j+2)·C(2j+1, j)`。
- `hs`：對稱性 `C(2j+1, j) = C(2j+1, (2j+1) − j)`，接著把 `(2j+1) − j` 改寫成 `j + 1`，得到 `hs : C(2j+1, j) = C(2j+1, j+1)`。

```lean
    rw [show j + 1 + (j + 1) = j + j + 1 + 1 by omega]
    rw [h1, ← hs, ← h2]
```

- 第一行把目標中 `2n = (j+1) + (j+1)` 改寫成 `j + j + 1 + 1`，讓它的形狀跟 `h1`、`h2` 的 `m + 1 = j + j + 1 + 1` 一致——`rw` 只認字面形狀，所以這一步是必要的「對齊」。
- `rw [h1]`：左邊換成 `(2j+2)·C(2j+1, j+1)`。
- `rw [← hs]`：由右往左用對稱性，`C(2j+1, j+1)` 換回 `C(2j+1, j)`。
- `rw [← h2]`：由右往左用吸收，`(2j+2)·C(2j+1, j)` 換成 `(j+1)·C(2j+2, j+1)`，正好等於右邊，`rw` 以 `rfl` 收尾。

### 定理：`Binomial.catalan_mul`

- **Lean 敘述**：

```lean
/-- **`(n + 1)·Cₙ = C(2n, n)`**。 -/
theorem catalan_mul (n : Nat) : (n + 1) * catalan n = choose (n + n) n := by
```

- **白話翻譯**：對任意 `n`，`(n + 1)` 乘上第 `n` 個 Catalan 數，等於中央二項式係數 `C(2n, n)`。
- **證明思路**：展開定義，乘法分配進減法，套用（★），剩下 `(n + 1)a − n·a = a`。
- **Lean 證明逐段解說**：

```lean
  have hle := choose_le_central n (n + 1)
  have h := succ_mul_choose_succ n
  unfold catalan
  rw [Nat.mul_sub, h]
  have : (n + 1) * choose (n + n) n = n * choose (n + n) n + choose (n + n) n := by grind
  omega
```

1. `hle : C(2n, n+1) ≤ C(2n, n)`：第 43 章的「中央最大」，確保定義裡的減法是正常減法（`catalan n` 真的是差）。
2. `h`：（★）。
3. `unfold catalan`：把 `catalan n` 換成它的定義 `C(2n, n) − C(2n, n+1)`。
4. `rw [Nat.mul_sub, h]`：`Nat.mul_sub` 是自然數版的分配律 `k·(a − b) = k·a − k·b`；再用 `h` 把 `(n+1)·C(2n, n+1)` 換成 `n·C(2n, n)`。目標變成 `(n+1)·a − n·a = a`（`a` 代表 `C(2n, n)`）。
5. `have : (n + 1)·a = n·a + a := by grind`：乘法展開交給 `grind`（本庫透過 `Minilib.Grind` 橋接的自動化 tactic，擅長環恆等式）。
6. `omega`：把 `n·a`、`a`、`(n+1)·a` 當成三個變數，由 `this` 推出 `(n+1)·a − n·a = a`。`omega` 本身不會展開兩個變數的乘積，所以第 5 步先把這個非線性事實準備好。

### 定理：`Binomial.succ_dvd_central`

- **Lean 敘述**：

```lean
/-- **`(n + 1) ∣ C(2n, n)`**。 -/
theorem succ_dvd_central (n : Nat) : n + 1 ∣ choose (n + n) n := ⟨catalan n, (catalan_mul n).symm⟩
```

- **白話翻譯**：對任意 `n`，`n + 1` 整除 `C(2n, n)`。等價地說，`C(2n, n)/(n + 1)` 是整數。
- **證明思路**：整除就是「存在商」，商取 `catalan n`，`catalan_mul` 正好說 `C(2n, n) = (n + 1)·catalan n`。
- **Lean 證明逐段解說**：整個證明是一個**證明項**（不進 tactic 模式）：
  - `n + 1 ∣ b` 定義上就是 `∃ c, b = (n + 1) * c`，所以用匿名建構子 `⟨見證, 證明⟩` 給出。
  - 見證（witness）是 `catalan n`。
  - 證明需要 `choose (n + n) n = (n + 1) * catalan n`；`catalan_mul n` 方向剛好相反，用 `.symm`（等式對稱）翻過來。

## 其他定理一覽

本章所有定理都已在上方精講（`succ_mul_choose_succ`、`catalan`、`catalan_mul`、`succ_dvd_central`），沒有其他輔助引理。

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `catalan` | `Cₙ := C(2n, n) − C(2n, n + 1)` | 定義 |
| `succ_mul_choose_succ` | `(n + 1)·C(2n, n + 1) = n·C(2n, n)` | 吸收恆等式兩次夾一次對稱性 |
| `catalan_mul` | `(n + 1)·Cₙ = C(2n, n)` | 乘法分配進減法 + （★） + `omega` |
| `succ_dvd_central` | `(n + 1) ∣ C(2n, n)` | 見證取 `catalan n` |

## 本章值得注意的 Lean 寫法

- **`unfold catalan`**：把定義展開。和 `rw [catalan]` 類似，但專門用來展開 `def`。
- **`rw` 前先「對齊形狀」**：`rw [show j + 1 + (j + 1) = j + j + 1 + 1 by omega]`。`rw` 是依字面樣式比對的，`(j+1) + (j+1)` 與 `j + j + 1 + 1` 雖然相等，但字面不同，必須先改寫才能套 `h1`。
- **`grind` 準備非線性事實，`omega` 收尾**：`omega` 只處理線性算術，遇到 `n * a` 會把它當成不透明的整體；所以先用 `grind` 證出 `(n+1)·a = n·a + a`，再交給 `omega`。這是本庫常見的分工。
- **整除的證明項 `⟨c, h⟩`**：`a ∣ b` 是存在命題，用匿名建構子直接給見證與等式。
- **`.symm`**：把 `x = y` 翻成 `y = x`。

## 小結

本章用無除法的定義 `Cₙ = C(2n, n) − C(2n, n + 1)` 加上吸收恆等式，證明 `(n + 1)·Cₙ = C(2n, n)`，從而「`C(2n, n)` 可被 `n + 1` 整除」。它是二項式係數系列（第 41–44 章）的收尾；目前函式庫中沒有其他模組匯入 `Catalan`，它只被最上層的 `Minilib.lean` 收錄。下一章起轉入線性代數，從第 45 章（`Matrix`）開始。
