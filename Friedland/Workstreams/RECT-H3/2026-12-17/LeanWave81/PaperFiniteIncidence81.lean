import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Glue finitely many pivot strata by one nonzero polynomial in the
same output variables. No number of strata is added to the dimension. -/
namespace RectangularH3.Paper
open scoped BigOperators
open MvPolynomial
universe u
variable {K O S : Type u} [Field K] [Fintype S]

theorem glue_thin_strata81 (images : S → (O → K) → Prop)
    (h : ∀ i, ∃ p : MvPolynomial O K, p ≠ 0 ∧
      ∀ y : O → K, images i y → eval y p = 0) :
    ∃ p : MvPolynomial O K, p ≠ 0 ∧
      ∀ y : O → K, (∃ i, images i y) → eval y p = 0 := by
  classical
  choose q hq hz using h
  refine ⟨∏ i, q i, Finset.prod_ne_zero_iff.mpr (fun i _ => hq i), ?_⟩
  rintro y ⟨i,hi⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i y hi)

#print axioms glue_thin_strata81
end RectangularH3.Paper
