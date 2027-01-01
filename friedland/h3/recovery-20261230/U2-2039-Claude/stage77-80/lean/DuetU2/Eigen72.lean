import DuetU2.Basis72
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# 第8.41節：`T = Δ + η⁻¹ B` の固有基底

`B` は部分関数 `sc`（辺 `a → sc a`）で与え、三本続く辺はなく（`sc³ = none`）、
道の上の対角成分は相異なるとする。固有ベクトル
`f_a = e_a + c₁ e_{sc a} + c₂ e_{sc² a}`、`c₁ = η⁻¹/(Δ_a - Δ_{sc a})`、`c₂ = c₁ η⁻¹/(Δ_a - Δ_{sc² a})`
を並べた行列 `E` について `T E = E Δ`（`TE_eq`）、`det E = 1`（`det_Em`）。
-/

namespace RectangularH3.DuetU2

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `T = Δ + η⁻¹ B`（列 `a` は `Δ_a e_a + η⁻¹ e_{sc a}`）。 -/
noncomputable def Tm (sc : ι → Option ι) (Δ : ι → ℂ) (η : ℂ) : Matrix ι ι ℂ :=
  fun a' a => (if a' = a then Δ a else 0) + (if sc a = some a' then η⁻¹ else 0)

/-- 二つ先。 -/
def sc2 (sc : ι → Option ι) (a : ι) : Option ι := (sc a).bind sc

/-- 係数 `c₁`。 -/
noncomputable def cf1 (sc : ι → Option ι) (Δ : ι → ℂ) (η : ℂ) (a : ι) : ℂ :=
  (sc a).elim 0 (fun b => η⁻¹ / (Δ a - Δ b))

/-- 係数 `c₂`。 -/
noncomputable def cf2 (sc : ι → Option ι) (Δ : ι → ℂ) (η : ℂ) (a : ι) : ℂ :=
  (sc2 sc a).elim 0 (fun c => cf1 sc Δ η a * η⁻¹ / (Δ a - Δ c))

/-- 固有ベクトルを並べた行列。 -/
noncomputable def Em (sc : ι → Option ι) (Δ : ι → ℂ) (η : ℂ) : Matrix ι ι ℂ :=
  fun b a => (if b = a then 1 else 0) + (if sc a = some b then cf1 sc Δ η a else 0) +
    (if sc2 sc a = some b then cf2 sc Δ η a else 0)

/-- 道の条件。 -/
structure PathCond (sc : ι → Option ι) (Δ : ι → ℂ) : Prop where
  three : ∀ a b c, sc a = some b → sc b = some c → sc c = none
  ne1 : ∀ a b, sc a = some b → Δ a ≠ Δ b
  ne2 : ∀ a b c, sc a = some b → sc b = some c → Δ a ≠ Δ c

variable {sc : ι → Option ι} {Δ : ι → ℂ}

theorem sum_sc_mul (f : ι → ℂ) (a' : ι) :
    ∑ b, (if sc b = some a' then (1 : ℂ) else 0) * f b =
      ∑ b ∈ univ.filter (fun b => sc b = some a'), f b := by
  rw [sum_filter]; exact sum_congr rfl (fun b _ => by split_ifs <;> simp)

/-- `(T E)_{a',a} = Δ_{a'} E_{a',a} + η⁻¹ Σ_{sc b = a'} E_{b,a}`。 -/
theorem TE_apply (η : ℂ) (a' a : ι) :
    (Tm sc Δ η * Em sc Δ η) a' a =
      Δ a' * Em sc Δ η a' a + η⁻¹ * ∑ b, Em sc Δ η b a * (if sc b = some a' then 1 else 0) := by
  simp only [mul_apply, Tm, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    if_true, mul_sum]
  congr 1
  exact sum_congr rfl (fun b _ => by split_ifs <;> simp [mul_comm])

set_option linter.unusedSimpArgs false in
theorem TE_eq (hP : PathCond sc Δ) (η : ℂ) :
    Tm sc Δ η * Em sc Δ η = Em sc Δ η * diagonal Δ := by
  ext a' a
  rw [TE_apply, mul_diagonal]
  rcases h1 : sc a with _ | b
  · have hE : ∀ x, Em sc Δ η x a = if x = a then 1 else 0 := fun x => by
      simp [Em, h1, sc2]
    simp only [hE, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, h1, reduceCtorEq,
      if_false, mul_zero, add_zero]
    split_ifs with h <;> simp [h]
  · rcases h2 : sc b with _ | c
    · have hab : a ≠ b := fun h => hP.ne1 a b h1 (by rw [h])
      have hE : ∀ x, Em sc Δ η x a = (if x = a then 1 else 0) +
          (if x = b then η⁻¹ / (Δ a - Δ b) else 0) := fun x => by
        simp only [Em, sc2, cf1, cf2, h1, h2, Option.bind_some, Option.elim_some, Option.elim_none,
          Option.some.injEq, reduceCtorEq, if_false, add_zero, @eq_comm _ b x]
      simp only [hE, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
        if_true, h1, h2, reduceCtorEq, if_false, mul_zero, add_zero, Option.some.injEq]
      have hD : Δ a - Δ b ≠ 0 := sub_ne_zero.mpr (hP.ne1 a b h1)
      by_cases ha : a' = a
      · subst ha; simp [hab, Ne.symm hab]
      · by_cases hb : a' = b
        · subst hb; simp only [ha, if_false, if_true, zero_add]; field_simp; ring
        · simp [ha, hb, Ne.symm hb]
    · have h3 : sc c = none := hP.three a b c h1 h2
      have hab : a ≠ b := fun h => hP.ne1 a b h1 (by rw [h])
      have hbc : b ≠ c := fun h => hP.ne1 b c h2 (by rw [h])
      have hac : a ≠ c := fun h => hP.ne2 a b c h1 h2 (by rw [h])
      have hE : ∀ x, Em sc Δ η x a = (if x = a then 1 else 0) +
          (if x = b then η⁻¹ / (Δ a - Δ b) else 0) +
          (if x = c then η⁻¹ / (Δ a - Δ b) * η⁻¹ / (Δ a - Δ c) else 0) := fun x => by
        simp only [Em, sc2, cf1, cf2, h1, h2, Option.bind_some, Option.elim_some,
          Option.some.injEq, @eq_comm _ b x, @eq_comm _ c x]
      simp only [hE, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
        if_true, h1, h2, h3, reduceCtorEq, if_false, mul_zero, add_zero, Option.some.injEq]
      have hD1 : Δ a - Δ b ≠ 0 := sub_ne_zero.mpr (hP.ne1 a b h1)
      have hD2 : Δ a - Δ c ≠ 0 := sub_ne_zero.mpr (hP.ne2 a b c h1 h2)
      by_cases ha : a' = a
      · subst ha; simp [hab, hac, Ne.symm hab, Ne.symm hac]
      · by_cases hb : a' = b
        · subst hb; simp only [ha, hbc, Ne.symm hbc, if_false, if_true, zero_add, add_zero]
          field_simp; ring
        · by_cases hc : a' = c
          · subst hc
            simp only [ha, hb, hbc, Ne.symm hbc, if_false, if_true, zero_add, add_zero]
            field_simp; ring
          · simp [ha, hb, hc, Ne.symm hb, Ne.symm hc]

/-- 残りの段数（`sc` で減る）。 -/
def remS (sc : ι → Option ι) (a : ι) : ℕ :=
  match sc a with
  | none => 0
  | some b => match sc b with
    | none => 1
    | some _ => 2

omit [Fintype ι] [DecidableEq ι] in
theorem remS_sc (hP : PathCond sc Δ) {a b : ι} (h : sc a = some b) : remS sc b < remS sc a := by
  unfold remS
  rcases h2 : sc b with _ | c
  · simp [h, h2]
  · simp [h, h2, hP.three a b c h h2]

theorem det_Em (hP : PathCond sc Δ) (η : ℂ) : (Em sc Δ η).det = 1 := by
  have hbt : BlockTriangular (Em sc Δ η) (remS sc) := by
    intro x a hlt
    simp only [Em]
    have hxa : x ≠ a := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have h1 : sc a ≠ some x := fun h => by
      have := remS_sc hP h; omega
    have h2 : sc2 sc a ≠ some x := fun h => by
      unfold sc2 at h
      rcases hb : sc a with _ | b
      · rw [hb] at h; simp at h
      · rw [hb, Option.bind_some] at h
        have := remS_sc hP hb; have := remS_sc hP h; omega
    simp [hxa, h1, h2]
  rw [hbt.det]
  refine prod_eq_one (fun r _ => ?_)
  have : (Em sc Δ η).toSquareBlock (remS sc) r = 1 := by
    ext x y
    rw [toSquareBlock_def, of_apply, one_apply]
    simp only [Em]
    have h1 : sc y.1 ≠ some x.1 := fun h => by
      have := remS_sc hP h; rw [x.2, y.2] at this; exact lt_irrefl _ this
    have h2 : sc2 sc y.1 ≠ some x.1 := fun h => by
      unfold sc2 at h
      rcases hb : sc y.1 with _ | b
      · rw [hb] at h; simp at h
      · rw [hb, Option.bind_some] at h
        have := remS_sc hP hb; have := remS_sc hP h; rw [x.2, y.2] at *; omega
    simp only [h1, h2, if_false, add_zero, Subtype.ext_iff]
  rw [this, det_one]

end RectangularH3.DuetU2
