import CoreFanRecordAligned304
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Clear the denominators of the actual joint chart together, allowing
distinct graph pivots and polynomial scalar readouts (denominator 1).
No record coordinate is independently resampled. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial RectangularH3.Contact
open scoped BigOperators
noncomputable section

theorem fan_joint_common_denominator318 {σ τ : Type*} [Fintype τ]
    (N D : τ → MvPolynomial σ ℂ) :
    ∃ (d : MvPolynomial σ ℂ) (a : τ → MvPolynomial σ ℂ),
      (∀ z, eval z d ≠ 0 ↔ ∀ i, eval z (D i) ≠ 0) ∧
      (∀ z, eval z d ≠ 0 → ∀ i,
        eval z (a i) / eval z d = eval z (N i) / eval z (D i)) := by
  classical
  let d := ∏ i, D i
  let a := fun i => N i * (∏ j ∈ Finset.univ.erase i, D j)
  have he (z : σ → ℂ) : eval z d ≠ 0 ↔ ∀ i, eval z (D i) ≠ 0 := by
    simp only [d,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
  refine ⟨d,a,he,fun z hz i => ?_⟩
  let p := ∏ j ∈ Finset.univ.erase i, D j
  have hp : p * D i = d := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hpz : eval z p * eval z (D i) = eval z d := by rw [← map_mul,hp]
  have hn : eval z p ≠ 0 := left_ne_zero_of_mul (hpz.symm ▸ hz)
  have hDi := (he z).mp hz i
  change eval z (N i * p) / eval z d = _
  rw [map_mul,← hpz]
  field_simp [hDi,hn]

#print axioms fan_joint_common_denominator318
end
end RectangularH3.FortyEight.SmallWide
