import CoreFanRationalGuard286

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial

/-- Dominance on one fixed rational chart rules out any nonzero
polynomial dependence, already after clearing the common denominator.
This is the input to the characteristic-zero differential criterion,
not itself a Jacobian rank claim. -/
theorem physical_dominant_num_nonzero414 {σ τ : Type*}
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ)
    (h : ∀ P : MvPolynomial τ ℂ, P ≠ 0 → ∃ x,
      eval x D ≠ 0 ∧ eval (fun i => eval x (A i) / eval x D) P ≠ 0)
    (P : MvPolynomial τ ℂ) (hp : P ≠ 0) :
    fanRecordGuardNum286 D A P ≠ 0 := by
  obtain ⟨x,hD,hP⟩ := h P hp
  intro hz
  have hh := fan_record_guard_clear286 D A P x hD
  rw [hz,map_zero] at hh
  exact (mul_ne_zero (pow_ne_zero _ hD) hP) hh.symm

#print axioms physical_dominant_num_nonzero414
end RectangularH3.FortyEight.SmallWide
