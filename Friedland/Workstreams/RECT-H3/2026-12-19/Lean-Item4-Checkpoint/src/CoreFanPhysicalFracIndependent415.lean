import CoreFanPhysicalDominantNumerator414
import Mathlib.RingTheory.Localization.FractionRing

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial
open scoped BigOperators
noncomputable section

private theorem physical_guard_clear_field415 {σ τ K : Type*} [Field K]
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ)
    (P : MvPolynomial τ ℂ) (f : MvPolynomial σ ℂ →+* K) (hD : f D ≠ 0) :
    f (fanRecordGuardNum286 D A P) =
      f D ^ P.totalDegree * eval₂ (f.comp C) (fun i => f (A i) / f D) P := by
  classical
  rw [fanRecordGuardNum286, MvPolynomial.eval₂_eq, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [map_mul,map_pow,RingHom.comp_apply,map_prod,div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hle := MvPolynomial.le_totalDegree hs
  have hd : f D ^ P.totalDegree =
      f D ^ (P.totalDegree - s.sum (fun _ e => e)) * f D ^ s.sum (fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  change _ = _ * (_ * (_ / f D ^ s.sum (fun _ e => e)))
  rw [hd]
  field_simp

/-- This is the defining injectivity of algebraic independence over ℂ,
with the scalar ring map written explicitly to avoid a new Mathlib import. -/
theorem physical_dominant_fraction_eval_injective415 {σ τ : Type*}
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ)
    (h : ∀ P : MvPolynomial τ ℂ, P ≠ 0 → ∃ x,
      eval x D ≠ 0 ∧ eval (fun i => eval x (A i) / eval x D) P ≠ 0) :
    let f := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
    Function.Injective (eval₂Hom (f.comp C) (fun i => f (A i) / f D)) := by
  let f := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hD : f D ≠ 0 := by
    obtain ⟨x,hx,_⟩ := h 1 one_ne_zero
    intro hz
    have he : D = 0 := hf (hz.trans (map_zero f).symm)
    exact hx (by simp [he])
  let ev := eval₂Hom (f.comp C) (fun i => f (A i) / f D)
  change Function.Injective ev
  intro P Q he
  apply sub_eq_zero.mp
  by_contra hn
  have hP : ev (P-Q) = 0 := by rw [map_sub,he,sub_self]
  have hh := physical_guard_clear_field415 D A (P-Q) f hD
  rw [show eval₂ (f.comp C) (fun i => f (A i) / f D) (P-Q) = 0 from hP, mul_zero] at hh
  exact physical_dominant_num_nonzero414 D A h (P-Q) hn (hf (hh.trans (map_zero f).symm))

#print axioms physical_dominant_fraction_eval_injective415
end
end RectangularH3.FortyEight.SmallWide
