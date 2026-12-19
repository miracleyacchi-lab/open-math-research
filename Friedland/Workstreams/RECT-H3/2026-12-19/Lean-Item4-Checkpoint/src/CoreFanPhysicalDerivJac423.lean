import CoreFanRecordJacobian286
import Mathlib.RingTheory.Derivation.Basic

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

private theorem physical_deriv_polynomial423 {σ K : Type*}
    [Fintype σ] [Field K] [Algebra ℂ K]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] K) (δ : Derivation ℂ K K) (P : MvPolynomial σ ℂ) :
    δ (f P) = ∑ j, f (pderiv j P) * δ (f (X j)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp [hP,hQ,add_mul,Finset.sum_add_distrib]
  | mul_X P i hP =>
    simp only [map_mul,δ.leibniz,smul_eq_mul,hP,pderiv_mul,map_add,pderiv_X,
      add_mul,mul_assoc,Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp

/-- Exact right-inverse input: dual derivations to the rational outputs
give every requested numerator Jacobian direction. The remaining
characteristic-zero step is construction of those derivations, not a
coordinate calculation or a specialization theorem. -/
theorem physical_deriv_dual_jac_onto423 {σ τ K : Type*} [Fintype σ]
    [Field K] [Algebra ℂ K]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] K) (D : MvPolynomial σ ℂ)
    (A : τ → MvPolynomial σ ℂ) (hD : f D ≠ 0)
    (dual : ∀ y : τ → K, ∃ δ : Derivation ℂ K K, ∀ i, δ (f (A i) / f D) = y i) :
    Function.Surjective ((fanRecordJacNum286 D A).map f).mulVec := by
  intro y
  obtain ⟨δ,hδ⟩ := dual (fun i => y i / f D ^ 2)
  refine ⟨fun j => δ (f (X j)),funext fun i => ?_⟩
  have hi := hδ i
  rw [δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hi
  rw [physical_deriv_polynomial423 f δ (A i), physical_deriv_polynomial423 f δ D] at hi
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,fanRecordJacNum286,map_sub,map_mul]
  simp_rw [sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have he : (f D) ^ 2 ≠ 0 := pow_ne_zero _ hD
  field_simp [hD] at hi
  exact hi

#print axioms physical_deriv_dual_jac_onto423
end
end RectangularH3.FortyEight.SmallWide
