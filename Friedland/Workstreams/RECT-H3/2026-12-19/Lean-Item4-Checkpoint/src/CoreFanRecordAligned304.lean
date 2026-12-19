import CoreFanRecordStrictJac303

/-! One exact full-chart rank seed replaces the separate density
hypothesis in the record alignment theorem. This does not construct
that seed for a geometric chart. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial RectangularH3.Contact

theorem fan_aligned_formal_record_of_seed304 {σ τ : Type*} [Fintype σ] [Fintype τ]
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ)
    (P : MvPolynomial τ ℂ) (hp : P ≠ 0)
    (actual : (σ → ℂ) → Prop) (hActual : Generic actual)
    (seed : ∃ x, eval x D ≠ 0 ∧ Function.Surjective (fanRecordJac286 D A x).mulVec) :
    ∃ x, actual x ∧ eval x D ≠ 0 ∧ eval (fun i => eval x (A i) / eval x D) P ≠ 0 ∧
      Function.Surjective (fanRecordJac286 D A x).mulVec := by
  obtain ⟨x,hD,hJ⟩ := seed
  exact fan_aligned_formal_record_jacobian286 D A
    (fan_rational_record_dense_of_jac303 D A x hD hJ) P hp actual hActual
    ⟨x,hD,hJ⟩

#print axioms fan_aligned_formal_record_of_seed304
end RectangularH3.FortyEight.SmallWide
