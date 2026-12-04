# 第 58 章　IntegralCS：積分的 Cauchy–Schwarz 不等式

> 原始檔：`Minilib/IntegralCS.lean`（約 74 行）　依賴：`Integral`（第 57 章）　新增公理：無

## 本章重點

這一章只證明一件事：**積分版的 Cauchy–Schwarz 不等式**——若 `f`、`g` 在閉區間 `[a, b]` 上連續，則

```
(∫ₐᵇ f·g)² ≤ (∫ₐᵇ f²) · (∫ₐᵇ g²)
```

招牌定理是 `integral_cauchy_schwarz`，它靠一個輔助定理 `quad_nonneg`（「平方的積分非負，展開後是一個二次式」）。整個證明的特色是**完全不用除法**：不去算判別式、不去除以 `∫ g²`，而是把參數代入成特殊值，讓二次式直接變成「某個正數 × (AC − B²)」，再用一個小引理 `nonneg_of_pos_mul` 把正數拿掉。本章沒有新增任何公理，只用到第 57 章（`Integral`）證好的積分線性與單調性。後面的第 59 章（`IntegralAbs`）、第 137 章（`SinSqIntegral`）、第 140 章（`FourierOrtho`）都會用到本章。

## 數學背景

### Cauchy–Schwarz 是什麼

你在線性代數學過向量版的 Cauchy–Schwarz 不等式：`(u·v)² ≤ (u·u)(v·v)`，意思是「兩個向量的內積，不會超過它們長度的乘積」。積分版只是把「向量」換成「函數」，把「內積 `u·v = ∑ uᵢvᵢ`」換成「`∫ f g`」——可以想成函數在每一點的值是無限多個分量，積分就是把分量相乘再加總。

### 經典的紙筆證明（判別式法）

令

- `A = ∫ f²`、`B = ∫ f g`、`C = ∫ g²`。

對任意實數 `s, t`，函數 `(s f + t g)²` 處處 `≥ 0`，所以它的積分也 `≥ 0`。把平方展開並用積分的線性：

```
Q(s, t) = ∫ (s f + t g)² = s²A + 2st B + t²C ≥ 0
```

課本通常取 `s = 1`，把 `Q(1, t) = A + 2Bt + Ct²` 看成 `t` 的二次函數：它永遠 `≥ 0`，所以判別式 `(2B)² − 4AC ≤ 0`，也就是 `B² ≤ AC`。但這個做法要處理 `C = 0`（二次式退化成一次式）的情況，而且判別式的論證在形式化時需要除法與配方。

### 本章的「無除法」做法

本章換一種代入方式，避免除法：

1. **若 `C > 0`**：代 `s = C`、`t = −B`：
   `Q(C, −B) = C²A − 2C B² + B²C = C²A − C B² = C·(AC − B²) ≥ 0`。
   因為 `C > 0`，可以推出 `AC − B² ≥ 0`。
2. **若 `C ≤ 0` 但 `A > 0`**：代 `s = B`、`t = −A`：
   `Q(B, −A) = B²A − 2AB² + A²C = A·(AC − B²) ≥ 0`，同理推出 `AC − B² ≥ 0`。
3. **若 `A ≤ 0` 且 `C ≤ 0`**：由 `Q(1, 0) = A ≥ 0`、`Q(0, 1) = C ≥ 0` 知道 `A = C = 0`。
   再由 `Q(1, 1) = 2B ≥ 0` 和 `Q(1, −1) = −2B ≥ 0` 得 `B = 0`，於是 `B² = 0 = AC`，不等式成立。

「`c > 0` 且 `c·x ≥ 0` ⇒ `x ≥ 0`」這一步本來是「兩邊除以 `c`」，本章用反證法寫成小引理 `nonneg_of_pos_mul`，同樣不用除法。

## 定義與符號

本章沒有新定義，沿用第 57 章的 `integral`（等分 Riemann 和的極限）與第 13 章（`Limits`）的 `ContinuousOn`：

```lean
def ContinuousOn (f : F → F) (a b : F) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ContinuousAt f x
```

意思是「對 `[a, b]` 裡每個點 `x`，`f` 在 `x` 連續」。

本章開頭先補了三個「連續函數的組合仍連續」的小定理，讓後面能把積分的線性套用在 `f·g`、`c·f`、`f + g` 上：

```lean
theorem continuousOn_mul {f g : Real → Real} {a b : Real} (hf : ContinuousOn f a b) (hg : ContinuousOn g a b) :
    ContinuousOn (fun x => f x * g x) a b := fun x h1 h2 => continuousAt_mul (hf x h1 h2) (hg x h1 h2)
```

這是一個「直接寫出證明項（term）」的證明：要證的 `ContinuousOn` 展開後是 `∀ x, a ≤ x → x ≤ b → …`，所以用 `fun x h1 h2 => …` 接收這三個參數，再把逐點的連續性 `hf x h1 h2`、`hg x h1 h2` 丟給第 13 章的 `continuousAt_mul`（兩個在某點連續的函數相乘仍在該點連續）。`continuousOn_const_mul`、`continuousOn_add` 寫法完全相同。

## 招牌定理精講

### 定理：`Minilib.Integral.quad_nonneg`

- **Lean 敘述**：

```lean
theorem quad_nonneg {f g : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hg : ContinuousOn g a b) (s t : Real) :
    0 ≤ s * s * integral (fun x => f x * f x) a b + (s * t + s * t) * integral (fun x => f x * g x) a b
      + t * t * integral (fun x => g x * g x) a b := by
```

- **白話翻譯**：
  - `hab : a ≤ b`：區間是正常方向（左端點不大於右端點）。
  - `hf`、`hg`：`f`、`g` 在 `[a, b]` 上連續。
  - `s t : Real`：任意兩個實數係數。
  - 結論：`s²·∫f² + 2st·∫fg + t²·∫g² ≥ 0`。注意原始碼把 `2st` 寫成 `s * t + s * t`、`s²` 寫成 `s * s`，這樣可以避免引入「2」這個常數與次方運算，方便 `grind` 處理。

  一句話：**`∫(s f + t g)² ≥ 0`，而且展開後就是 A、B、C 的二次式。**

- **證明思路**：
  1. 被積函數 `s²·f² + 2st·fg + t²·g²` 處處等於 `(s f + t g)² ≥ 0`，所以它 `≥` 常數函數 0。
  2. 用積分的單調性：`∫ 0 ≤ ∫ (那個函數)`。
  3. 左邊 `∫ 0 = 0·(b − a) = 0`；右邊用線性拆成三項 `s²∫f² + 2st∫fg + t²∫g²`。

- **Lean 證明逐段解說**：

```lean
  have cA := continuousOn_const_mul (s * s) (continuousOn_mul hf hf)
  have cB := continuousOn_const_mul (s * t + s * t) (continuousOn_mul hf hg)
  have cC := continuousOn_const_mul (t * t) (continuousOn_mul hg hg)
```

先準備三個連續性證明：`s²·f²`、`2st·fg`、`t²·g²` 都在 `[a, b]` 上連續。因為第 57 章的線性定理 `integral_add`、`integral_const_mul` 都要求被積函數連續（積分才存在），這些是「通行證」。

```lean
  have hm := integral_mono (f := fun _ => 0)
    (g := fun x => s * s * (f x * f x) + (s * t + s * t) * (f x * g x) + t * t * (g x * g x)) hab
    (fun x _ _ => continuousAt_const 0 x) (continuousOn_add (continuousOn_add cA cB) cC)
    (fun x _ _ => by have := sq_nonneg (s * f x + t * g x); grind)
```

這是紙筆證明的第 1、2 步。`integral_mono`（第 57 章）說：在 `[a, b]` 上 `f ≤ g` ⇒ `∫ f ≤ ∫ g`。這裡用「具名參數」`(f := …)`、`(g := …)` 明確指定兩個函數：`f` 是常數 0、`g` 是展開後的二次式。後面三個參數分別是：常數 0 連續、二次式連續、以及逐點不等式 `0 ≤ 二次式`。最後這個逐點不等式用 `sq_nonneg (s * f x + t * g x)`（任何數的平方 `a * a ≥ 0`，見第 4 章）得到 `0 ≤ (s f x + t g x)²`，再交給 `grind` 去展開平方、對上二次式。

```lean
  rw [integral_const, zero_mul, integral_add hab (continuousOn_add cA cB) cC, integral_add hab cA cB,
    integral_const_mul _ hab (continuousOn_mul hf hf), integral_const_mul _ hab (continuousOn_mul hf hg),
    integral_const_mul _ hab (continuousOn_mul hg hg)] at hm
  exact hm
```

第 3 步：在假設 `hm` 上連續改寫。

- `integral_const`：`∫ c = c·(b − a)`，所以左邊 `∫ 0` 變成 `0 * (b − a)`，再用 `zero_mul` 變成 `0`。
- 兩次 `integral_add`：把 `∫ (X + Y + Z)` 拆成 `∫ X + ∫ Y + ∫ Z`（先拆外層 `(X + Y) + Z`，再拆 `X + Y`）。
- 三次 `integral_const_mul`：把常數係數提到積分外面，`∫ s²·f² = s²·∫ f²` 等等。

改寫完的 `hm` 剛好就是目標，用 `exact hm` 收尾。

### 定理：`Minilib.Integral.integral_cauchy_schwarz`

- **Lean 敘述**：

```lean
theorem integral_cauchy_schwarz {f g : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hg : ContinuousOn g a b) :
    integral (fun x => f x * g x) a b * integral (fun x => f x * g x) a b
      ≤ integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b := by
```

- **白話翻譯**：`f`、`g` 是兩個在 `[a, b]`（`a ≤ b`）上連續的實函數，則 `(∫ fg)·(∫ fg) ≤ (∫ f²)·(∫ g²)`。一句話：**積分內積的平方不超過兩個「長度平方」的乘積。**

- **證明思路**：就是上面「數學背景」裡的三種情況：`C > 0`、`C ≤ 0 且 A > 0`、`A, C ≤ 0`（此時 `A = C = B = 0`）。

- **Lean 證明逐段解說**：

```lean
  generalize hA : integral (fun x => f x * f x) a b = A
  generalize hB : integral (fun x => f x * g x) a b = B
  generalize hC : integral (fun x => g x * g x) a b = C
  have Q := quad_nonneg hab hf hg; rw [hA, hB, hC] at Q
```

`generalize hA : 表達式 = A` 的意思是：「把目標中所有出現的這個長長的積分式，換成一個新變數 `A`，並記下等式 `hA`」。這樣之後的代數運算就只是三個實數 `A, B, C` 之間的事，`grind` 看到的也是簡短的變數。接著拿到 `quad_nonneg` 的結論 `Q`（它還帶著兩個未給定的參數 `s t`），用 `rw` 把裡面的積分也換成 `A, B, C`。此時

```
Q : ∀ (s t : Real), 0 ≤ s * s * A + (s * t + s * t) * B + t * t * C
```

```lean
  have q1 := Q C (-B); have q2 := Q B (-A); have q3 := Q 1 1; have q4 := Q 1 (-1)
  have q5 := Q 1 0; have q6 := Q 0 1
```

一口氣把需要的六個特殊值代進去，對應紙筆證明中的 `Q(C, −B)`、`Q(B, −A)`、`Q(1, 1)`、`Q(1, −1)`、`Q(1, 0)`、`Q(0, 1)`。之後 `grind` 會在脈絡中看到這些假設並自動使用。

```lean
  by_cases hCp : 0 < C
  · exact (by
      have := nonneg_of_pos_mul hCp (x := A * C - B * B) (by grind); grind)
```

情況一：`C > 0`。`nonneg_of_pos_mul hCp (x := A*C - B*B) (證明)` 需要一個證明 `0 ≤ C * (A*C − B*B)`，這由 `grind` 從 `q1`（展開後恰為 `C(AC − B²) ≥ 0`）得到。於是拿到 `0 ≤ A*C − B*B`，最後的 `grind` 把它移項成目標 `B*B ≤ A*C`。

```lean
  · by_cases hAp : 0 < A
    · have := nonneg_of_pos_mul hAp (x := A * C - B * B) (by grind); grind
```

情況二：`C ≤ 0` 但 `A > 0`。完全同樣的手法，只是改用 `q2`（`A(AC − B²) ≥ 0`）。

```lean
    · have : B = 0 := by grind
      subst this; grind
```

情況三：`A ≤ 0` 且 `C ≤ 0`。`grind` 從 `q5`（`A ≥ 0`）、`q6`（`C ≥ 0`）、`q3`（`2B + A + C ≥ 0`）、`q4`（`A − 2B + C ≥ 0`）推出 `B = 0`。`subst this` 把所有 `B` 換成 `0`，剩下 `0 * 0 ≤ A * C`，再用 `grind` 結束（此時 `A = C = 0`）。

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `continuousOn_mul` | `f`、`g` 在 `[a, b]` 連續 ⇒ `f·g` 也連續 | 逐點套用 `continuousAt_mul` |
| `continuousOn_const_mul` | `f` 連續 ⇒ `c·f` 連續 | 逐點套用 `continuousAt_const_mul` |
| `continuousOn_add` | `f`、`g` 連續 ⇒ `f + g` 連續 | 逐點套用 `continuousAt_add` |
| `nonneg_of_pos_mul` | `c > 0` 且 `0 ≤ c·x` ⇒ `0 ≤ x` | 分情況：若 `x < 0`，由 `mul_lt_mul_left` 得 `c·x < c·0 = 0` 與假設矛盾；否則 `grind` 直接得證 |

`nonneg_of_pos_mul` 的原始碼：

```lean
theorem nonneg_of_pos_mul {c x : Real} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hx : x < 0
  · have := mul_lt_mul_left hx hc; grind
  · grind
```

## 本章值得注意的 Lean 寫法

- **`generalize h : e = x`**：把目標中的表達式 `e` 全部替換成新變數 `x`，並保留等式 `h : e = x`。適合在「表達式很長、但之後只需要把它當成一個數」的時候使用，讓自動化 tactic（如 `grind`）看到更簡潔的式子。
- **具名參數 `(f := …)`**：呼叫定理時，可以用 `(參數名 := 值)` 指定某個（通常是隱式的）參數。本章 `integral_mono (f := fun _ => 0) (g := …)` 明確告訴 Lean 兩個要比較的函數是什麼，否則 Lean 可能猜不出來。`nonneg_of_pos_mul hCp (x := A * C - B * B)` 也是同樣用法。
- **`fun x h1 h2 => …` 作為證明**：當要證的命題是 `∀ x, P x → Q x → R x` 的形式，可以直接寫一個函數當作證明（見第 1 章「命題即型別」）。`fun x _ _ => …` 中的底線表示那兩個假設用不到。
- **`by_cases h : P`**：把證明分成「`P` 成立」與「`P` 不成立」兩支，兩支分別用 `·` 開頭書寫。
- **`subst this`**：當有假設 `B = 0`（變數 = 某值），`subst` 會把所有 `B` 都換掉並刪去這個變數。
- **`exact (by …)`**：在 `exact` 裡面再開一個 tactic 區塊，效果和直接寫 tactic 相同，這裡只是寫法上的習慣。
- **`have q1 := Q C (-B); have q2 := …`**：分號 `;` 讓多個 tactic 寫在同一行，依序執行。

## 小結

本章用「平方的積分非負」加上巧妙的代入值，在完全不用除法的情況下證明了積分版的 Cauchy–Schwarz 不等式。核心是 `quad_nonneg`（把 `∫(s f + t g)²` 展開成二次式）和 `integral_cauchy_schwarz`（分三種情況代入特殊值）。接下來第 59 章（`IntegralAbs`）會用本章補上的連續性小定理與積分技巧證明 `|∫ f| ≤ ∫ |f|`；第 137 章（`SinSqIntegral`）、第 140 章（`FourierOrtho`）等章也會 `import` 本章。
