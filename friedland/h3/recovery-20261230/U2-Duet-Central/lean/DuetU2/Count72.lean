import DuetU2.Sys72

/-!
# 第8.41〜8.43節：η = 0 の連立系 (72) の次元

`ℂ^P = V^{k+1} ⊕ ℂ^w`（`V = ℂ^v`、`P = (k+1)v + w`）を指標 `Idx = (Fin (k+1) × Fin v) ⊕ Fin w` で表す。
`N(x, y) = Σ x_i + J y`（`J` は末尾 `w` 座標への埋め込み）、`D₀` は成分 `i` に `α_i`、`y` に `α_*` を掛ける。
η = 0 での出力 `C₀ = B₁x₁ + B₂x₂` は、座標 `c` の成分 `γ c` を座標 `c + w (mod v)` に `κ` 倍で送る写像として
一般化する（`w = 0` の場合の `(ω-1) α_1^r x_1` も含む）。

区間の長さが `b_j = k + [u_j + w ≥ v]`（`j < S`、`u_{j+1} = (u_j + w) mod v`）のとき、解空間の次元は
`u_S + l - (b_S + 1) v`（`l = kv + w`、自然数の引き算）以下である（`count72`）。

証明は論文どおり：前向きに「区間 `j` の入力は先頭 `u_j` 座標にしかない」、後ろ向きに「最後の区間が零なら
全区間が零」を座標ごとの Vandermonde 系（`Local72`）で示し、最後の区間の空間の次元を座標ごとに数える。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable (k v w : ℕ)

/-- 指標：成分 `i ≤ k` と座標 `c < v`、または末尾の `w` 座標。 -/
abbrev Idx := (Fin (k + 1) × Fin v) ⊕ Fin w

variable {k v w}

/-- 指標の座標。 -/
def crd (hw : w < v) : Idx k v w → Fin v
  | Sum.inl ic => ic.2
  | Sum.inr c' => ⟨v - w + c', by omega⟩

@[simp] theorem crd_inl (hw : w < v) (ic : Fin (k + 1) × Fin v) :
    crd hw (Sum.inl ic : Idx k v w) = ic.2 := rfl

@[simp] theorem crd_inr_val (hw : w < v) (c' : Fin w) :
    ((crd hw (Sum.inr c' : Idx k v w) : Fin v) : ℕ) = v - w + c' := rfl

/-- 節点。 -/
def nd (α : Fin (k + 1) → ℂ) (αs : ℂ) : Idx k v w → ℂ
  | Sum.inl ic => α ic.1
  | Sum.inr _ => αs

/-- `A_i = N D₀^i` の行。 -/
noncomputable def Arow (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (i : ℕ) (c : Fin v) :
    Idx k v w → ℂ :=
  fun a => if crd hw a = c then nd α αs a ^ i else 0

/-- 巡回 `c ↦ c + w`。 -/
def rot (hw : w < v) : Equiv.Perm (Fin v) :=
  haveI : NeZero v := ⟨by omega⟩
  Equiv.addRight (⟨w, hw⟩ : Fin v)

theorem rot_val (hw : w < v) (c : Fin v) : ((rot hw c : Fin v) : ℕ) = (c + w) % v := by
  have : NeZero v := ⟨by omega⟩
  simp [rot, Fin.val_add]

/-- η = 0 での出力の行。 -/
noncomputable def Orow (hw : w < v) (γ : Fin v → Fin (k + 1)) (κ : ℕ → Fin v → ℂ) (j : ℕ)
    (t : Fin v) : Idx k v w → ℂ :=
  fun a => if a = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) then κ j t else 0

/-- 座標 `c` の上の指標。 -/
abbrev Fib (hw : w < v) (c : Fin v) := {a : Idx k v w // crd hw a = c}

theorem sum_Arow (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (i : ℕ) (c : Fin v)
    (ξ : Idx k v w → ℂ) :
    ∑ a, ξ a * Arow hw α αs i c a =
      vrow (fun x : Fib hw c => nd α αs x.1) i ⬝ᵥ (fun x : Fib hw c => ξ x.1) := by
  classical
  simp only [Arow, mul_ite, mul_zero, dotProduct, vrow]
  rw [← Finset.sum_filter, Finset.sum_subtype (univ.filter fun a => crd hw a = c)
    (p := fun a => crd hw a = c) (by simp)]
  exact sum_congr rfl (fun x _ => mul_comm _ _)

theorem sum_Orow (hw : w < v) (γ : Fin v → Fin (k + 1)) (κ : ℕ → Fin v → ℂ) (j : ℕ)
    (t : Fin v) (ξ : Idx k v w → ℂ) :
    ∑ a, ξ a * Orow hw γ κ j t a =
      κ j t * ξ (Sum.inl (γ ((rot hw).symm t), (rot hw).symm t)) := by
  classical
  simp only [Orow, mul_ite, mul_zero]
  rw [sum_ite_eq']; simp [mul_comm]

theorem card_Fib (hw : w < v) (c : Fin v) :
    Fintype.card (Fib (k := k) hw c) = k + 1 + if v - w ≤ (c : ℕ) then 1 else 0 := by
  classical
  rw [Fintype.card_subtype]
  have himg : ((univ : Finset (Fin (k + 1))).image (fun i => (Sum.inl (i, c) : Idx k v w))).card
      = k + 1 := by
    rw [card_image_of_injective _ (fun i j h => by simpa using h), card_univ, Fintype.card_fin]
  by_cases h : v - w ≤ (c : ℕ)
  · have : univ.filter (fun a : Idx k v w => crd hw a = c) =
        insert (Sum.inr ⟨(c : ℕ) - (v - w), by omega⟩)
          ((univ : Finset (Fin (k + 1))).image (fun i => (Sum.inl (i, c) : Idx k v w))) := by
      ext a
      rcases a with ⟨i, c''⟩ | c'
      · simp only [mem_filter, mem_univ, true_and, crd_inl, mem_insert, mem_image]
        constructor
        · rintro rfl; exact Or.inr ⟨i, rfl⟩
        · rintro (e | ⟨j, e⟩)
          · cases e
          · simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact e.2.symm
      · simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, Fin.ext_iff,
          crd_inr_val, Sum.inr.injEq]
        constructor
        · intro e; left; omega
        · rintro (e | ⟨j, e⟩)
          · omega
          · cases e
    rw [this, card_insert_of_notMem (by simp), himg, if_pos h]
  · have : univ.filter (fun a : Idx k v w => crd hw a = c) =
        (univ : Finset (Fin (k + 1))).image (fun i => (Sum.inl (i, c) : Idx k v w)) := by
      ext a
      rcases a with ⟨i, c''⟩ | c'
      · simp only [mem_filter, mem_univ, true_and, crd_inl, mem_image]
        constructor
        · rintro rfl; exact ⟨i, rfl⟩
        · rintro ⟨j, e⟩
          simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact e.2.symm
      · simp only [mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff, crd_inr_val]
        constructor
        · intro e; omega
        · rintro ⟨j, e⟩; cases e
    rw [this, himg, if_neg h]

theorem nd_injective (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α) (αs : ℂ)
    (hαs : ∀ i, α i ≠ αs) (c : Fin v) :
    Function.Injective (fun x : Fib (k := k) hw c => nd α αs x.1) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  simp only at hxy
  apply Subtype.ext
  rcases x with ⟨i, cx⟩ | x' <;> rcases y with ⟨i', cy⟩ | y'
  · simp only [nd] at hxy
    simp only [crd_inl] at hx hy
    simp only [Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨hα hxy, hx.trans hy.symm⟩
  · exact absurd hxy (hαs i)
  · exact absurd hxy.symm (hαs i')
  · have h1 := congrArg Fin.val hx; have h2 := congrArg Fin.val hy
    rw [crd_inr_val] at h1 h2
    simp only [Sum.inr.injEq]
    exact Fin.ext (by omega)

theorem nd_ne_zero (α : Fin (k + 1) → ℂ) (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs0 : αs ≠ 0)
    (a : Idx k v w) : nd α αs a ≠ 0 := by
  rcases a with ⟨i, c⟩ | c' <;> simp [nd, hα0, hαs0]

end RectangularH3.DuetU2

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

/-! ### 数え上げの算術 -/

theorem sum_range_ge (v a : ℕ) :
    ∑ c ∈ range v, (if a ≤ c then 1 else 0) = v - a := by
  rw [sum_boole, show (range v).filter (fun c => a ≤ c) = Ico a v by
    ext c; simp only [mem_filter, mem_range, mem_Ico]; omega]
  simp

theorem sum_range_lt (v u : ℕ) (hu : u ≤ v) :
    ∑ c ∈ range v, (if u ≤ c then 0 else 1) = u := by
  have : ∀ c, (if u ≤ c then 0 else 1) = if c < u then 1 else 0 := by
    intro c; split_ifs <;> omega
  simp only [this]
  rw [sum_boole, show (range v).filter (fun c => c < u) = range u by
    ext c; simp only [mem_filter, mem_range]; omega]
  simp

/-- 最後の区間の座標ごとの次元の合計。 -/
theorem sum72_bound (k v w u b : ℕ) (hw : w < v) (hu : u < v) :
    ∑ c : Fin v, (k + 1 + (if v - w ≤ (c : ℕ) then 1 else 0) -
        (b + 1 - (if u ≤ (c : ℕ) then 0 else 1) + 1)) ≤ u + (k * v + w) - (b + 1) * v := by
  rw [Fin.sum_univ_eq_sum_range (fun c => k + 1 + (if v - w ≤ c then 1 else 0) -
    (b + 1 - (if u ≤ c then 0 else 1) + 1)) v]
  rcases Nat.lt_or_ge b k with hbk | hbk
  · -- 切り捨てなし
    have hterm : ∀ c, k + 1 + (if v - w ≤ c then 1 else 0) - (b + 1 - (if u ≤ c then 0 else 1) + 1)
        = (k - b - 1) + (if v - w ≤ c then 1 else 0) + (if u ≤ c then 0 else 1) := by
      intro c; split_ifs <;> omega
    simp only [hterm]
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_ge,
      sum_range_lt v u hu.le]
    have h1 : (k - b - 1) * v = k * v - (b + 1) * v := by
      rw [Nat.sub_sub, Nat.sub_mul]
    have h2 : (b + 1) * v ≤ k * v := Nat.mul_le_mul_right v (by omega)
    rw [mul_comm v, h1]
    omega
  · rcases Nat.eq_or_lt_of_le hbk with hbk' | hbk'
    · subst hbk'
      have hterm : ∀ c, k + 1 + (if v - w ≤ c then 1 else 0) - (k + 1 - (if u ≤ c then 0 else 1) + 1)
          = if v - w ≤ c ∧ c < u then 1 else 0 := by
        intro c; split_ifs <;> omega
      simp only [hterm]
      rw [sum_boole, show (range v).filter (fun c => v - w ≤ c ∧ c < u) = Ico (v - w) u by
        ext c; simp only [mem_filter, mem_range, mem_Ico]; omega]
      simp only [Nat.card_Ico, Nat.cast_id]
      have : (k + 1) * v = k * v + v := by ring
      omega
    · have hterm : ∀ c, k + 1 + (if v - w ≤ c then 1 else 0) - (b + 1 - (if u ≤ c then 0 else 1) + 1)
          = 0 := by
        intro c; split_ifs <;> omega
      simp only [hterm, sum_const_zero]
      exact Nat.zero_le _

end RectangularH3.DuetU2
