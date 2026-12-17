import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Integral

/-! Rational chart parameter count with no extra parameter for the reciprocal
of a determinant. This bound is before choosing actual pivot charts. -/
namespace RectangularH3.Paper
open Algebra Cardinal
universe u
variable {K I O : Type u} [Field K]

theorem fractionRing_algebraic80 (A : Type u) [CommRing A] [IsDomain A] :
    Algebra.IsAlgebraic A (FractionRing A) := by
  constructor
  intro x
  obtain ⟨p,q,rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
  rw [IsFractionRing.mk'_eq_div]
  have hq : algebraMap A (FractionRing A) (q : A) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.property
  refine ⟨Polynomial.C (q : A) * Polynomial.X - Polynomial.C p, ?_, ?_⟩
  · intro hp
    have hs := congrArg (fun f : Polynomial A => f.coeff 1) hp
    have hq' : (q : A) ≠ 0 := nonZeroDivisors.coe_ne_zero q
    apply hq'
    simp at hs
  · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      ← mul_div_assoc, mul_div_cancel_left₀ _ hq, sub_self]

theorem rational_param_trdeg80 :
    trdeg K (FractionRing (MvPolynomial I K)) = #I := by
  let A := MvPolynomial I K
  let : Algebra.IsAlgebraic A (FractionRing A) := fractionRing_algebraic80 A
  let : FaithfulSMul A (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing A)).mpr (IsFractionRing.injective A _)
  have h := trdeg_add_eq K A (A := FractionRing A)
  rw [trdeg_eq_zero (R := A) (A := FractionRing A), add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] at h
  exact h.symm

theorem rational_param_dependent80 [Fintype I] [Fintype O]
    (F : O → FractionRing (MvPolynomial I K)) (h : Fintype.card I < Fintype.card O) :
    ¬ AlgebraicIndependent K F := by
  intro hF
  apply (not_le.mpr h)
  have hh := hF.cardinalMk_le_trdeg
  rw [rational_param_trdeg80, Cardinal.mk_fintype, Cardinal.mk_fintype] at hh
  exact_mod_cast hh

#print axioms rational_param_trdeg80
#print axioms rational_param_dependent80
end RectangularH3.Paper
