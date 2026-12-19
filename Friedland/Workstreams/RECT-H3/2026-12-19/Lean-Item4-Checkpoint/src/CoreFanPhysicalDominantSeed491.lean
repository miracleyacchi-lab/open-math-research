import CoreFanPhysicalFinitePresentation490
import CoreFanPhysicalFracIndependent415
import CoreFanPhysicalDualSeed424

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

/-- Exact characteristic-zero Jacobian converse for one fixed common rational chart. -/
theorem physical_dominant_seed491 {σ τ : Type*} [Fintype σ] [Fintype τ]
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ)
    (h : ∀ P : MvPolynomial τ ℂ, P ≠ 0 → ∃ x,
      eval x D ≠ 0 ∧ eval (fun i => eval x (A i) / eval x D) P ≠ 0) :
    ∃ x, eval x D ≠ 0 ∧ Function.Surjective (fanRecordJac286 D A x).mulVec := by
  classical
  have hD : D ≠ 0 := by
    obtain ⟨x,hx,_⟩ := h 1 one_ne_zero
    intro hz
    exact hx (by simp [hz])
  apply physical_dual_fraction_seed424 D A hD
  exact physical_dual_of_independent490 _
    (physical_dominant_fraction_eval_injective415 D A h)
#print axioms physical_dominant_seed491
end
end RectangularH3.FortyEight.SmallWide
