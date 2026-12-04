# 第 28 章　Function：單射、滿射、雙射與 Cantor 定理

> 原始檔：`Minilib/Function.lean`（約 149 行）　依賴：`Set`（第 11 章）　新增公理：無

## 本章重點

這一章整理「函式」最基本的性質：**單射**（不同輸入給不同輸出）、**滿射**（每個輸出都被打到）、**雙射**（兩者都成立）。它證明了：合成保持這些性質；有左（右）反函式就是單射（滿射）；**雙射 ⇔ 有雙邊反函式**（`bijective_iff_has_inverse`）；以及函式與集合的「像／原像」互動。壓軸是 **Cantor 定理**（`cantor`）：任何集合 `α` 都無法「滿射」到它的所有子集 `Set α`——這是「無限也有大小之分」的起點。本章的雙射概念會在第 29 章（`SetTheory`）的 Schröder–Bernstein 定理與第 30 章（`Finite`）的鴿籠原理用到。

## 數學背景

### 三種函式

設 `f : α → β`（從集合 `α` 送到集合 `β` 的函式）。

- **單射**（injective，又稱一對一）：`f a₁ = f a₂` 就一定 `a₁ = a₂`。也就是「不會兩個不同的輸入撞到同一個輸出」。例：`n ↦ 2n`（在自然數上）是單射；`x ↦ x²`（在整數上）不是，因為 `(−1)² = 1²`。
- **滿射**（surjective，又稱映成）：對每個 `b ∈ β`，都有某個 `a` 使 `f a = b`。也就是「值域蓋滿整個 `β`」。例：`n ↦ 2n` 在自然數上不是滿射（打不到奇數）。
- **雙射**（bijective）：既單射又滿射，也就是 `α` 和 `β` 的元素「一個配一個，剛好配完」。

### 反函式

- `g` 是 `f` 的**左反函式**（left inverse）：對所有 `x`，`g (f x) = x`（先做 `f` 再做 `g` 會回到原點）。
- `g` 是 `f` 的**右反函式**（right inverse）：對所有 `y`，`f (g y) = y`。

直覺：有左反函式 ⇒ `f` 不會丟失資訊 ⇒ 單射；有右反函式 ⇒ 每個 `y` 都能找到來源 `g y` ⇒ 滿射。反過來，雙射時對每個 `y` 恰有一個原像，把它挑出來就是反函式。

### 像與原像

- **像**（image）`f(s) = { f a | a ∈ s }`：把 `s` 裡的元素都送過去得到的集合。
- **原像**（preimage）`f⁻¹(t) = { a | f a ∈ t }`：所有「被送進 `t`」的元素。

一般只有 `s ⊆ f⁻¹(f(s))` 與 `f(f⁻¹(t)) ⊆ t`；若 `f` 單射，前者變等號；若 `f` 滿射，後者變等號。

### Cantor 定理與對角論證

**Cantor 定理**：對任何集合 `α`，不存在從 `α` 到「`α` 的所有子集」的滿射。

紙筆證明（對角論證）：假設 `f : α → Set α` 是滿射。造一個「搗蛋集合」
`D = { x ∈ α | x ∉ f(x) }`。
因為 `f` 是滿射，存在 `a` 使 `f(a) = D`。問：`a ∈ D` 嗎？

- 若 `a ∈ D`，依 `D` 的定義 `a ∉ f(a) = D`，矛盾。
- 若 `a ∉ D`，那 `a ∉ f(a)`，依定義 `a ∈ D`，矛盾。

兩邊都矛盾，所以這樣的 `f` 不存在。意義：`Set α` 永遠比 `α`「嚴格更大」，例如自然數的子集族不可數。

## 定義與符號

### 沿用 Lean core 的定義

`Function.Injective`、`Function.Surjective`、`Function.LeftInverse`、`Function.RightInverse` 都**不是本章定義的**，而是 Lean core 內建（原始碼註解說明這樣做是為了與 Mathlib 相容）。它們的意思是：

| 名稱 | 意思 |
|---|---|
| `Function.Injective f` | 對所有 `a₁ a₂`，`f a₁ = f a₂ → a₁ = a₂` |
| `Function.Surjective f` | 對所有 `b`，`∃ a, f a = b` |
| `Function.LeftInverse g f` | 對所有 `x`，`g (f x) = x` |
| `Function.RightInverse g f` | 對所有 `y`，`f (g y) = y` |

另外 `image f s`、`preimage f t` 來自第 11 章（`Set`）：`image f s` 是 `fun b => ∃ a, a ∈ s ∧ f a = b`，`preimage f t` 是 `fun a => f a ∈ t`。

### 本章新定義：雙射

```lean
/-- **雙射**：既單射又滿射。 -/
def Bijective (f : α → β) : Prop := Function.Injective f ∧ Function.Surjective f
```

`Bijective f` 是一個命題，就是兩個命題用「且」`∧` 接起來。所以有 `hf : Bijective f` 時，`hf.left` 是單射的證明、`hf.right` 是滿射的證明。整章放在命名空間 `Minilib.Fn` 裡，所以完整名稱是 `Minilib.Fn.Bijective`。

開頭的 `variable {α : Type u} {β : Type v} {γ : Type w}` 宣告了三個型別變數，`u v w` 是「宇宙層級」（universe level，Lean 為了避免悖論而給型別分的層級，初學可以先忽略，當成「任何型別都行」）。

## 招牌定理精講

### 定理：`Minilib.Fn.bijective_iff_has_inverse`

- **Lean 敘述**：

```lean
theorem bijective_iff_has_inverse {f : α → β} :
    Bijective f ↔ ∃ g : β → α, Function.LeftInverse g f ∧ Function.RightInverse g f := by
```

- **白話翻譯**：對任意函式 `f : α → β`，**`f` 是雙射，若且唯若存在一個函式 `g : β → α`，同時是 `f` 的左反函式與右反函式**（也就是 `g (f x) = x` 且 `f (g y) = y`）。

- **證明思路**：
  - （⇒）`f` 滿射，所以對每個 `y` 都「存在」原像；從每個存在敘述中**挑一個**原像當 `g y`，就有 `f (g y) = y`（右反）。再證左反：`f (g (f a)) = f a`，由單射得 `g (f a) = a`。
  - （⇐）有左反 ⇒ 單射；有右反 ⇒ 滿射（下面兩個輔助定理）。

- **Lean 證明逐段解說**：

```lean
  constructor
  · intro ⟨hinj, hsurj⟩
    let g : β → α := fun b => Classical.choose (hsurj b)
    have hg : ∀ b, f (g b) = b := fun b => Classical.choose_spec (hsurj b)
    exact ⟨g, fun a => hinj (hg (f a)), hg⟩
```

- `constructor` 把 `↔` 拆成兩個方向。
- `intro ⟨hinj, hsurj⟩`：拆開 `Bijective f`，得到單射 `hinj` 與滿射 `hsurj`。
- `hsurj b` 的型別是 `∃ a, f a = b`。**`Classical.choose`**（選擇函式）可以從「存在某個 `a`」這個證明中「取出」一個具體的 `a`；**`Classical.choose_spec`** 則保證取出來的東西確實滿足性質，也就是 `f (Classical.choose (hsurj b)) = b`。這一步用到「選擇公理」（Lean core 的 `Classical.choice`），是本定理唯一非構造性的地方。
- `let g` 定義反函式；`hg` 說它是右反函式。
- 最後 `exact ⟨g, 左反, 右反⟩`：左反的證明是 `fun a => hinj (hg (f a))`——`hg (f a)` 給出 `f (g (f a)) = f a`，丟給單射 `hinj` 就得到 `g (f a) = a`。

```lean
  · intro ⟨g, hl, hr⟩
    exact ⟨injective_of_leftInverse hl, surjective_of_rightInverse hr⟩
```

反方向直接套用兩個輔助定理：

```lean
theorem injective_of_leftInverse {f : α → β} {g : β → α} (h : Function.LeftInverse g f) :
    Function.Injective f := fun a b hab => by rw [← h a, ← h b, hab]

theorem surjective_of_rightInverse {f : α → β} {g : β → α} (h : Function.RightInverse g f) :
    Function.Surjective f := fun b => ⟨g b, h b⟩
```

- 單射：要證 `a = b`。`rw [← h a, ← h b]` 把目標中的 `a`、`b` 分別換成 `g (f a)`、`g (f b)`（`←` 表示「由右往左」使用等式 `g (f a) = a`），再用 `hab : f a = f b` 改寫，兩邊就一樣了。
- 滿射：對每個 `b`，原像就是 `g b`，證明是 `h b : f (g b) = b`。

### 定理：`Minilib.Fn.cantor`

- **Lean 敘述**：

```lean
theorem cantor (f : α → Set α) : ¬ Function.Surjective f := by
```

- **白話翻譯**：對任意型別 `α` 與任意函式 `f : α → Set α`（把每個元素對應到 `α` 的一個子集），**`f` 都不是滿射**。

- **證明思路**：就是上面「數學背景」的對角論證：令 `D = {x | x ∉ f x}`，若 `f a = D`，則 `a ∈ f a ↔ a ∉ f a`，不論哪種情況都矛盾。

- **Lean 證明逐段解說**：

```lean
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (fun x => ¬ x ∈ f x)
```

`¬ P` 在 Lean 裡就是 `P → False`，所以 `intro hsurj` 假設 `f` 是滿射，目標變成 `False`（推出矛盾）。`fun x => ¬ x ∈ f x` 就是搗蛋集合 `D`（別忘了集合就是 `α → Prop`）。對它用滿射，得到 `a` 與 `ha : f a = D`。

```lean
  have h : a ∈ f a ↔ ¬ a ∈ f a := by
    constructor
    · intro hmem; have := hmem; rw [ha] at this; exact this
    · intro hn; rw [ha]; exact hn
```

證明關鍵的「自相矛盾的等價」：
- （→）有 `hmem : a ∈ f a`，複製一份後用 `ha` 把 `f a` 改寫成 `D`，得到 `a ∈ D`，而按定義 `a ∈ D` 就是 `¬ a ∈ f a`，所以 `exact this` 成立（Lean 會把定義攤開比對）。
- （←）有 `hn : ¬ a ∈ f a`，目標 `a ∈ f a` 改寫成 `a ∈ D`，也就是 `¬ a ∈ f a`，正是 `hn`。

```lean
  cases em (a ∈ f a) with
  | inl hin => exact (h.mp hin) hin
  | inr hout => exact hout (h.mpr hout)
```

用排中律 `em`（第 2 章 `Logic` 的唯一公理）分兩種情況：
- `a ∈ f a`：`h.mp hin` 得到 `¬ a ∈ f a`，再套到 `hin` 上得到 `False`。
- `a ∉ f a`：`h.mpr hout` 得到 `a ∈ f a`，被 `hout` 否定，得到 `False`。

（`h.mp` 是 `↔` 的「左推右」，`h.mpr` 是「右推左」。）

## 其他定理一覽

| 名稱 | 白話敘述 | 證明手法（一句話） |
|---|---|---|
| `injective_id`、`surjective_id`、`bijective_id` | 恆等函式 `x ↦ x` 是單射、滿射、雙射 | 直接寫證明項，例如滿射的原像就是 `b` 本身（`⟨b, rfl⟩`）。 |
| `injective_comp` | 兩個單射的合成 `x ↦ g (f x)` 是單射 | `fun _ _ h => hf (hg h)`：先用 `g` 單射，再用 `f` 單射。 |
| `surjective_comp` | 兩個滿射的合成是滿射 | 對 `c` 先找 `g` 的原像 `b`，再找 `f` 的原像 `a`，`rw` 接起來。 |
| `bijective_comp` | 兩個雙射的合成是雙射 | 組合前兩條。 |
| `injective_of_comp` | 若 `g ∘ f` 單射，則 `f` 單射 | `f a = f b` 兩邊套 `g` 後用 `g ∘ f` 的單射性。 |
| `surjective_of_comp` | 若 `g ∘ f` 滿射，則 `g` 滿射 | `c` 在 `g ∘ f` 下的原像 `a`，則 `f a` 是 `c` 在 `g` 下的原像。 |
| `injective_of_leftInverse` | 有左反函式 ⇒ 單射 | 見上方精講。 |
| `surjective_of_rightInverse` | 有右反函式 ⇒ 滿射 | 見上方精講。 |
| `inverse_unique` | 若 `g` 是右反、`h` 是左反，則對所有 `b`，`g b = h b` | `calc`：`g b = h (f (g b)) = h b`。 |
| `preimage_image_of_injective` | `f` 單射 ⇒ `f⁻¹(f(s)) = s` | `Set.ext`；若 `f x = f a` 則由單射 `x = a`。 |
| `image_preimage_of_surjective` | `f` 滿射 ⇒ `f(f⁻¹(t)) = t` | `Set.ext`；`b ∈ t` 時取滿射給的原像 `a`。 |
| `image_inter_of_injective` | `f` 單射 ⇒ `f(s ∩ t) = f(s) ∩ f(t)` | `Set.ext`；`⊇` 方向兩個原像 `a`、`a'` 由單射知相等。 |

## 本章值得注意的 Lean 寫法

- **`Classical.choose` / `Classical.choose_spec`**：從一個 `∃ x, P x` 的證明裡「挑出」一個 `x`（`choose`），並保證 `P x` 成立（`choose_spec`）。這是選擇公理在 Lean 中的樣子，用到它的定義通常要標成 `noncomputable`（本章是在證明裡用 `let`，所以不需要）。
- **`let g : β → α := …`**：在證明中定義一個局部的「值」（這裡是函式），之後的 `have`、`exact` 都可以使用它，而且 Lean 記得它的定義。
- **`intro ⟨hinj, hsurj⟩`**：`intro` 搭配角括號模式，一邊引入假設一邊拆開 `∧` 或 `∃`。
- **`rw [← h a]`**：`←` 讓等式反向使用（把右邊換成左邊）。
- **`calc`**（`inverse_unique`）：一連串等式的鏈式證明，每一步 `_ = … := 理由`，`_` 代表上一行的右邊。
- **`show g (f a) = c`**：把目標「換個寫法」成定義上相等的形式，讓後面的 `rw` 看得到 `g (f a)` 這個樣子（原本是 `(fun x => g (f x)) a = c`）。
- **`cases em p with | inl … | inr …`**：用排中律分情況；`inl` 是「左邊成立（`p`）」、`inr` 是「右邊成立（`¬p`）」。
- **集合即謂詞**：`fun x => ¬ x ∈ f x` 直接就是一個 `Set α`，這是 `Set α := α → Prop` 的好處——寫「集合建構式 `{x | …}`」只要寫一個函式。

## 小結

本章把單射、滿射、雙射與反函式的關係完整整理一遍，招牌是「雙射 ⇔ 有雙邊反函式」（用選擇公理挑原像）與 Cantor 對角論證。這些是「比較集合大小」的語言：第 29 章（`SetTheory`）用它證明 Schröder–Bernstein 定理與可數性結果，第 30 章（`Finite`）用單射寫出鴿籠原理。
