# 第 154 章　Mobius：一般 Möbius 變換保持雙曲幾何

> 原始檔：`Minilib/Mobius.lean`（約 137 行）　依賴：`Hyperbolic`（第 153 章）　新增公理：無

## 本章重點

本章證明：**任何實係數、行列式為 1 的 Möbius 變換 `z ↦ (az + b)/(cz + d)`（`ad − bc = 1`），都把上半平面送到上半平面，而且保持雙曲距離的不變量 `Δ`。**
第 153 章（`Hyperbolic`）只處理了三種「零件」：平移、伸縮、反演 `−1/z`。本章的關鍵是一個很簡單的定理 `invariant_comp`——「兩個保持 `Δ` 的變換接起來（合成）仍然保持 `Δ`」——再把一般的 Möbius 變換拆成這幾個零件的合成。
招牌定理是 `invariant_comp`、`mobius_invariant`，另外還驗證了經典的虛部公式 `Im M(z) = Im z / |cz + d|²`（`mobius_im`）。整個模組沒有新增任何公理。

## 數學背景

### 上半平面與雙曲不變量（複習第 153 章）

**Poincaré 上半平面**（Poincaré upper half-plane）是所有虛部為正的複數 `z = x + iy`（`y > 0`）組成的集合，在上面可以定義一種「彎曲」的距離——雙曲距離。本庫把複數 `z` 寫成實數對 `(x, y) : Real × Real`，`z.1` 是實部、`z.2` 是虛部。

雙曲距離 `d(z, w)` 完全由下面這個量決定：

```
Δ(z, w) = |z − w|² / (Im z · Im w)      （而 cosh d = 1 + Δ/2）
```

所以「某個變換 `T` 保持雙曲距離」等價於「`Δ(Tz, Tw) = Δ(z, w)`」。為了避免除法，第 153 章把它寫成**交叉相乘**的形式：

```
|Tz − Tw|² · (Im z · Im w) = |z − w|² · (Im Tz · Im Tw)
```

這就是 `Invariant T` 的意思（定義在第 153 章）。

### Möbius 變換

**Möbius 變換**（又叫分式線性變換）是形如

```
M(z) = (az + b) / (cz + d)
```

的函數。當 `a, b, c, d` 都是實數且 `ad − bc = 1` 時（這組矩陣 `[[a, b], [c, d]]` 構成的群叫 `SL₂(ℝ)`），`M` 恰好是上半平面的「雙曲等距變換」——它保持雙曲距離，就像歐氏平面的旋轉、平移保持普通距離一樣。

### 關鍵想法：拆成零件

紙筆上的證明靠「拆解」：

- **`c = 0` 的情形**：此時 `ad = 1`，所以 `M(z) = (a/d) z + b/d`，就是「先伸縮 `a/d` 倍，再平移 `b/d`」。注意 `a/d = a · a = a² > 0`（因為 `1/d = a`），伸縮倍率是正數，才會保持上半平面。
- **`c ≠ 0` 的情形**：做長除法可得

  ```
  (az + b)/(cz + d) = a/c − 1 / (c² (z + d/c))
  ```

  （驗算：通分後分子是 `a c (z + d/c) − 1 = acz + ad − 1 = acz + bc`，再除以 `c²(z + d/c) = c(cz + d)` 得 `(az + b)/(cz + d)`，這裡用到 `ad − 1 = bc`。）
  所以 `M` = 「平移 `d/c`」→「反演 `−1/z`」→「伸縮 `1/c²`」→「平移 `a/c`」四步合成。

而第 153 章已經證明這三種零件都保持上半平面與 `Δ`。剩下只要證明：**保持 `Δ` 的變換合成以後還是保持 `Δ`**。直覺上很明顯：`Δ(T(S z), T(S w)) = Δ(S z, S w) = Δ(z, w)`。但因為 `Invariant` 是交叉相乘的形式（沒有除法），要把兩條等式「接起來」時，必須在兩邊同乘再約掉 `Im(Sz)·Im(Sw)`，而約掉需要它不為 0——這就是為什麼合成定理需要額外假設「`S` 保持上半平面」（`Upper S`），以保證 `Im(Sz) > 0`。

### 虛部公式

複變課本常見的公式：對 `M(z) = (az+b)/(cz+d)`、`ad − bc = 1`，

```
Im M(z) = Im z / |cz + d|²
```

它直接說明了「`Im z > 0` ⇒ `Im M(z) > 0`」。本章在 `c ≠ 0` 時，從上面的拆解直接算出這個公式。

## 定義與符號

本章沿用第 153 章的 `dsq`（`|z − w|²`）、`Invariant`、`translate`（平移）、`dilate`（伸縮）、`invert`（反演 `−1/z`），並新增兩個定義。

### `Upper`：保持上半平面

```lean
/-- 保持上半平面。 -/
def Upper (T : Real × Real → Real × Real) : Prop := ∀ z : Real × Real, 0 < z.2 → 0 < (T z).2
```

- `T`：平面上的一個變換（把點對 `(x, y)` 送到點對）。
- `Upper T` 是一個命題（`Prop`）：對每個點 `z`，只要虛部 `z.2 > 0`，`T z` 的虛部也 `> 0`。也就是「`T` 把上半平面送進上半平面」。

### `mobius`：Möbius 變換

```lean
/-- **Möbius 變換**（實係數，`ad − bc = 1`）。 -/
noncomputable def mobius (a b c d : Real) (z : Real × Real) : Real × Real :=
  if c = 0 then translate (b * inv d) (dilate (a * inv d) z)
  else translate (a * inv c) (dilate (inv (c * c)) (invert (translate (d * inv c) z)))
```

- `a b c d`：四個實係數；`inv d` 是 `1/d`（本庫的倒數函式）。
- 定義**直接採用上面的拆解**，而不是寫 `(az+b)/(cz+d)` 的複數除法：
  - `c = 0`：先 `dilate (a/d)`，再 `translate (b/d)`。
  - `c ≠ 0`：依序 `translate (d/c)` → `invert` → `dilate (1/c²)` → `translate (a/c)`（Lean 的函式套用要由內往外讀）。
- 值得注意：`c ≠ 0` 這一支根本沒有用到 `b`。這不是錯誤——在 `ad − bc = 1` 的前提下，`b` 由 `a, c, d` 決定（`b = (ad − 1)/c`），而上面的長除法公式也確實只含 `a, c, d`。所以這個定義只在 `ad − bc = 1` 時才等於 `(az+b)/(cz+d)`。
- `noncomputable`：因為用到實數的 `inv` 與「`c = 0` 是否成立」的判斷（實數相等無法用程式判定），Lean 無法產生可執行的程式碼，所以要標記為不可計算（見第 1 章）。
- 檔案開頭的 `attribute [local instance] Classical.propDecidable` 讓任何命題（包括 `c = 0`）都能用在 `if … then … else` 裡：它用古典邏輯宣稱「每個命題都可判定」。

## 招牌定理精講

### 定理：`Minilib.Hyperbolic.invariant_comp`

- **Lean 敘述**：

```lean
theorem invariant_comp {T S : Real × Real → Real × Real} (hT : Invariant T) (hS : Invariant S) (hSu : Upper S) :
    Invariant (fun z => T (S z)) := fun z w hz hw => by
```

- **白話翻譯**：
  - `T`、`S`：兩個平面變換。
  - `hT : Invariant T`：`T` 保持雙曲不變量 `Δ`。
  - `hS : Invariant S`：`S` 也保持 `Δ`。
  - `hSu : Upper S`：`S` 把上半平面送進上半平面。
  - 結論：先做 `S` 再做 `T` 的合成 `z ↦ T (S z)` 也保持 `Δ`。

  一句話：**保持雙曲不變量的變換，合成後仍保持（只要先做的那個保持上半平面）。**

- **證明思路**：取上半平面兩點 `z, w`。記 `P = Im(Sz) · Im(Sw)`（由 `hSu` 知 `P > 0`）。
  1. 由 `S` 不變：`|Sz − Sw|² · (Im z Im w) = |z − w|² · P`。……(1)
  2. 由 `T` 不變（作用在 `Sz, Sw` 上，它們在上半平面）：`|TSz − TSw|² · P = |Sz − Sw|² · (Im TSz Im TSw)`。……(2)
  3. 要證的是 `|TSz − TSw|² · (Im z Im w) = |z − w|² · (Im TSz Im TSw)`。兩邊同乘 `P` 之後，左邊用 (2) 換掉、再用 (1) 換掉，就變成右邊乘 `P`。
  4. 因為 `P > 0`，可以把 `P` 約掉。

- **Lean 證明逐段解說**：

```lean
  have h1 := hS z w hz hw
  have h2 := hT (S z) (S w) (hSu z hz) (hSu w hw)
  have hp : 0 < (S z).2 * (S w).2 := mul_pos (hSu z hz) (hSu w hw)
```

`h1` 是等式 (1)；`h2` 是等式 (2)，其中 `hSu z hz` 提供「`Im(Sz) > 0`」這個前提。`hp` 是 `P > 0`，用第 4 章的 `mul_pos`（正數乘正數為正）。

```lean
  apply FTCbridge.cancel hp
  show dsq (T (S z)) (T (S w)) * (z.2 * w.2) * ((S z).2 * (S w).2)
    = dsq z w * ((T (S z)).2 * (T (S w)).2) * ((S z).2 * (S w).2)
```

`apply FTCbridge.cancel hp` 把目標從 `x = y` 換成 `x * P = y * P`（這就是第 3 步「兩邊同乘 `P`」，反過來看就是第 4 步的「約掉 `P`」）。`show` 把新目標明確寫出來，方便閱讀並讓 Lean 展開成這個形狀。

```lean
  have : dsq (T (S z)) (T (S w)) * (z.2 * w.2) * ((S z).2 * (S w).2)
      = (dsq (T (S z)) (T (S w)) * ((S z).2 * (S w).2)) * (z.2 * w.2) := by grind
  rw [this, h2]
  have : dsq (S z) (S w) * ((T (S z)).2 * (T (S w)).2) * (z.2 * w.2)
      = (dsq (S z) (S w) * (z.2 * w.2)) * ((T (S z)).2 * (T (S w)).2) := by grind
  rw [this, h1]; grind
```

這是第 3 步的「代換」：先用 `grind`（環恆等式自動化）把乘法重新結合、交換，湊出 `h2` 的左邊，`rw [h2]` 換掉；再湊出 `h1` 的左邊，`rw [h1]` 換掉；最後剩下的兩邊只差乘法順序，`grind` 收尾。

```lean
where
  FTCbridge.cancel {x y P : Real} (hP : 0 < P) (h : x * P = y * P) : x = y := by
    have := mul_inv_cancel P (fun e => hP.2 e.symm)
    calc x = x * P * inv P := by rw [mul_assoc, this, mul_one]
      _ = y * P * inv P := by rw [h]
      _ = y := by rw [mul_assoc, this, mul_one]
```

`where` 子句在定理後面順手定義一個輔助引理 `FTCbridge.cancel`（全名是 `invariant_comp.FTCbridge.cancel`）：若 `P > 0` 且 `x·P = y·P`，則 `x = y`。證法是兩邊乘 `1/P`。`hP.2` 取出「`0 ≠ P`」——在本庫裡 `a < b` 被定義成 `a ≤ b ∧ a ≠ b`（第 4 章），所以 `.2` 是「不相等」的部分；`e.symm` 把 `P = 0` 翻成 `0 = P`。後面的 `cancel_pos` 就是把這個輔助引理公開成正式名字。

### 定理：`Minilib.Hyperbolic.mobius_invariant`

- **Lean 敘述**：

```lean
theorem mobius_invariant {a b c d : Real} (h : a * d - b * c = 1) : Invariant (mobius a b c d) := by
```

- **白話翻譯**：`a b c d` 是實數，`h` 說行列式 `ad − bc = 1`。結論：Möbius 變換 `mobius a b c d` 保持雙曲不變量 `Δ`，也就是說它是上半平面的雙曲等距變換。

- **證明思路**：分 `c = 0` 與 `c ≠ 0` 兩種情形。每種情形都把 `mobius` 寫成零件的合成，再反覆套用 `invariant_comp`。每次套用都需要三件事：外層零件不變、內層合成不變、內層合成保持上半平面。

- **Lean 證明逐段解說**：

```lean
  by_cases hc : c = 0
  · have e : mobius a b c d = fun z => translate (b * inv d) (dilate (a * inv d) z) := by
      funext z; unfold mobius; rw [ite_eq_left hc]
    rw [e]; exact invariant_comp (translate_invariant _) (dilate_invariant _) (dilate_upper' (scale_pos h hc))
```

`by_cases hc : c = 0` 分兩種情形。在 `c = 0` 這支：先證明 `mobius a b c d` 等於「伸縮後平移」這個函數 `e`。`funext z` 是「函數外延性」：要證兩個函數相等，只要證它們在每個 `z` 上的值相等。`unfold mobius` 展開定義，`ite_eq_left hc`（Lean core 引理：條件成立時 `if c then t else e = t`）把 `if` 化掉。
然後 `invariant_comp` 的三個前提分別是：平移不變（第 153 章 `translate_invariant`）、伸縮不變（`dilate_invariant`）、伸縮保持上半平面——這需要倍率 `a/d > 0`，由本章的 `scale_pos` 提供（下面「其他定理」會說明）。

```lean
  · have e : mobius a b c d
        = fun z => translate (a * inv c) ((fun w => dilate (inv (c * c)) (invert (translate (d * inv c) w))) z) := by
      funext z; unfold mobius; rw [ite_eq_right hc]
    rw [e]
```

`c ≠ 0` 這支：同樣先把 `mobius` 改寫成「最外層平移 `a/c`」套在「內層三步合成」之上的形式，把內層刻意包成一個 `fun w => …`，讓它的形狀剛好符合 `invariant_comp` 的 `fun z => T (S z)`。`ite_eq_right hc` 是條件不成立時的版本。

```lean
    refine invariant_comp (translate_invariant _) ?_ ?_
    · refine invariant_comp (dilate_invariant _) ?_ ?_
      · exact invariant_comp invert_invariant (translate_invariant _) (translate_upper _)
      · exact upper_comp (fun _ hz => invert_upper hz) (translate_upper _)
    · exact upper_comp (dilate_upper' (inv_pos (cc_pos hc))) (upper_comp (fun _ hz => invert_upper hz) (translate_upper _))
```

`refine … ?_ ?_` 先填好已知的部分，留下兩個問號作為新目標。整個結構是一棵樹：

1. 最外層：`translate (a/c)` 不變；剩下要證「內層三步合成」不變（第一個 `?_`）且保持上半平面（第二個 `?_`）。
2. 內層三步不變：再拆成「`dilate (1/c²)` 不變」與「`invert ∘ translate (d/c)` 不變且保持上半平面」；後者又是一次 `invariant_comp`（反演不變 + 平移不變 + 平移保持上半平面）。
3. 內層三步保持上半平面：用 `upper_comp`（保持上半平面的變換合成仍保持）把三個零件接起來；伸縮倍率 `1/c² > 0` 由 `inv_pos (cc_pos hc)` 給出（`cc_pos`：`c ≠ 0` ⇒ `c·c > 0`；`inv_pos`：正數的倒數為正）。

注意在 `c ≠ 0` 這支，證明完全沒有用到 `h : ad − bc = 1`——因為 `mobius` 在這支的定義本來就是四個零件的合成，不管係數為何都保持 `Δ`。`h` 只在 `c = 0` 時用來保證伸縮倍率為正。

### 定理：`Minilib.Hyperbolic.mobius_im`

- **Lean 敘述**：

```lean
theorem mobius_im {a b c d : Real} (hc : c ≠ 0) (z : Real × Real) (hz : 0 < z.2) :
    (mobius a b c d z).2 = z.2 * inv ((c * z.1 + d) * (c * z.1 + d) + (c * z.2) * (c * z.2)) := by
```

- **白話翻譯**：`c ≠ 0`，`z = (x, y)` 是上半平面的點（`y > 0`）。結論：`M(z)` 的虛部等於 `y / ((cx + d)² + (cy)²)`；而 `(cx + d)² + (cy)²` 正是 `|cz + d|²`。所以這就是 `Im M(z) = Im z / |cz + d|²`。（這個定理不需要 `ad − bc = 1`。）

- **證明思路**：
  1. 平移不改虛部；`translate (d/c)` 後點變成 `(x + d/c, y)`。
  2. 反演 `−1/z` 的虛部是 `y / ((x + d/c)² + y²)`。
  3. 伸縮 `1/c²` 把虛部乘上 `1/c²`；最外層平移不改虛部。所以 `Im M(z) = (1/c²) · y / ((x+d/c)² + y²)`。
  4. 代數：`c² · ((x + d/c)² + y²) = (cx + d)² + (cy)²`，再用 `(1/A)(1/B) = 1/(AB)` 合併即可。

- **Lean 證明逐段解說**：

```lean
  unfold mobius; rw [ite_eq_right hc]
  show inv (c * c) * (z.2 * inv ((z.1 + d * inv c) * (z.1 + d * inv c) + z.2 * z.2)) = _
```

展開定義、選 `c ≠ 0` 那支後，用 `show` 直接寫出「第 1～3 步算完的虛部」。Lean 會自動檢查這個寫法跟展開後的式子在定義上相同（平移不改第二座標、伸縮乘上倍率、反演的第二座標公式），所以這行就完成了紙筆證明的前三步。

```lean
  have hn : 0 < (z.1 + d * inv c) * (z.1 + d * inv c) + z.2 * z.2 := by
    have := sq_nonneg (z.1 + d * inv c); have := mul_pos hz hz; grind
  have ic := mul_inv_cancel c hc
  have e : c * c * ((z.1 + d * inv c) * (z.1 + d * inv c) + z.2 * z.2)
      = (c * z.1 + d) * (c * z.1 + d) + (c * z.2) * (c * z.2) := by
    have : c * (z.1 + d * inv c) = c * z.1 + d := by
      rw [left_distrib, show c * (d * inv c) = d * (c * inv c) by grind, ic, mul_one]
    grind
```

`hn`：分母 `(x + d/c)² + y² > 0`（平方非負加上正數 `y²`）。`e` 是第 4 步的代數恆等式；關鍵小步是 `c · (x + d/c) = cx + d`，用分配律與 `c · (1/c) = 1`（`ic`）得到，剩下交給 `grind`。

```lean
  rw [← e, ← inv_mul_inv' (cc_pos hc) hn]; grind
```

把目標右邊的 `|cz + d|²` 換回 `c² · (…)`（`← e` 表示由右往左改寫），再用本章的 `inv_mul_inv'`（`1/x · 1/y = 1/(xy)`，`x, y > 0`）把 `1/(c² · B)` 拆成 `1/c² · 1/B`，兩邊只差乘法順序，`grind` 收尾。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `upper_comp` | 保持上半平面的兩個變換，合成仍保持上半平面 | 直接把兩個假設接起來（一行 λ 式） |
| `translate_upper` | 平移保持上半平面 | 平移不改虛部，`fun _ h => h` |
| `cancel_pos` | `P > 0` 且 `xP = yP` ⇒ `x = y` | 直接引用 `invariant_comp.FTCbridge.cancel` |
| `sq_pos_of_mul` | 若 `c · e = 1`，則 `c · c > 0` | 非負由 `sq_nonneg`；若 `c·c = 0` 則 `1 = (ce)² = c²e² = 0` 矛盾 |
| `dilate_upper'` | 倍率 `k > 0` 的伸縮保持上半平面（寫成 `Upper` 形式） | 包裝第 153 章的 `dilate_upper` |
| `scale_pos` | `ad − bc = 1` 且 `c = 0` ⇒ 伸縮倍率 `a/d > 0` | 由 `ad = 1` 推出 `1/d = a`，故 `a/d = a·a`，再用 `sq_pos_of_mul` |
| `cc_pos` | `c ≠ 0` ⇒ `c · c > 0` | `sq_pos_of_mul` 配上 `c · (1/c) = 1` |
| `mobius_upper` | `ad − bc = 1` ⇒ Möbius 變換保持上半平面 | `unfold` 後 `split` 分兩支，各自把零件的「保持上半平面」接起來 |
| `inv_mul_inv'` | `x, y > 0` ⇒ `1/x · 1/y = 1/(xy)` | 用 `cancel_pos` 兩邊乘 `xy` 後比較 |

## 本章值得注意的 Lean 寫法

- **`where` 子句**：寫在定理證明後面，用來定義只給這個定理用的輔助引理。它的全名會掛在主定理名稱底下（這裡是 `invariant_comp.FTCbridge.cancel`），所以後面的 `cancel_pos` 可以用這個全名引用它。
- **證明寫成 `fun z w hz hw => by …`**：`Invariant T` 的定義是一個「對所有 `z w`、若 `0 < z.2`、`0 < w.2` 則……」的命題，證明它就是寫一個接收這四個參數的函式（命題即型別，見第 1 章）。
- **`by_cases hc : c = 0`**：分「`c = 0`」與「`c ≠ 0`」兩種情形；需要排中律，本章靠 `Classical.propDecidable` 提供。
- **`unfold mobius; split`**（在 `mobius_upper`）：`split` 會把目標裡的 `if … then … else …` 拆成兩個子目標，並把條件放進假設；`rename_i hc` 替這個自動產生、沒有名字的假設取名為 `hc`。
- **`ite_eq_left` / `ite_eq_right`**：Lean core 的引理，分別在條件成立／不成立時把 `if c then t else e` 化成 `t` / `e`。
- **`funext z`**：函數外延性，證兩個函數相等只需逐點相等。
- **`refine … ?_ ?_`**：填入部分證明，把 `?_` 位置留成新目標，之後用 `·` 一個個處理。
- **`show …`**：把目標改寫成「定義上相同」的明確形式，Lean 會檢查兩者只差展開定義。在 `mobius_im` 中它一次就完成了平移、反演、伸縮三步的虛部計算。
- **`hP.2`**：本庫的 `<` 定義成 `≤ ∧ ≠`，所以 `0 < P` 的第二個分量是 `0 ≠ P`。

## 小結

本章用「合成保持不變量」這個簡單的定理 `invariant_comp`，加上把 Möbius 變換拆成平移、伸縮、反演的技巧，證明了所有 `ad − bc = 1` 的實 Möbius 變換都是上半平面的雙曲等距變換（`mobius_upper`、`mobius_invariant`），並驗證了虛部公式 `Im M(z) = Im z/|cz + d|²`（`mobius_im`）。這是雙曲幾何入門的收尾，目前函式庫裡沒有其他模組再 `import Minilib.Mobius`（只被總匯入檔 `Minilib.lean` 收錄）。
