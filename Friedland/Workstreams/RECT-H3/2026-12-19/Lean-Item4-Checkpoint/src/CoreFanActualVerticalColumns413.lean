import CoreFanActualVerticalJet412

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective

/-- One actual Gale column matrix gives every old-support section using
constant coefficients from its base column preimage. -/
theorem actual_vertical_old_columns413 {I J C : Type*}
    [Fintype J] [Fintype C]
    (P : Submodule ℂ (J → ℂ)) (A : Matrix I J (Polynomial ℂ))
    (T : Matrix J C (Polynomial ℂ)) (hT : A * T = 0)
    (hSeed : range (atParam T 0).mulVecLin = P)
    (dP : P →ₗ[ℂ] ((J → ℂ) ⧸ P))
    (hJet : ∀ (p : P) (u : C → ℂ), atParam T 0 *ᵥ u = p.val →
      dP p = P.mkQ (pCoeff 1 T *ᵥ u)) :
    ∀ p : P, ∃ V : Matrix J Unit (Polynomial ℂ),
      (atParam V 0).col () = p.val ∧ A * V = 0 ∧
        dP p = P.mkQ ((pCoeff 1 V).col ()) := by
  classical
  intro p
  have hp : p.val ∈ range (atParam T 0).mulVecLin := hSeed.symm ▸ p.property
  obtain ⟨u,hu⟩ := hp
  let U : Matrix C Unit ℂ := Matrix.of fun j _ => u j
  let V : Matrix J Unit (Polynomial ℂ) := T * U.map Polynomial.C
  have hU₁ : pCoeff 1 (U.map Polynomial.C) = 0 := by
    ext i j
    simp [pCoeff]
  have hU₀ : pCoeff 0 (U.map Polynomial.C) = U := by
    rw [coeff_zero_matrix132,atParam_const]
  refine ⟨V,?_,?_,?_⟩
  · rw [show V = T * U.map Polynomial.C from rfl,atParam_mul,atParam_const]
    exact hu
  · rw [show V = T * U.map Polynomial.C from rfl,← Matrix.mul_assoc,hT,Matrix.zero_mul]
  · rw [show V = T * U.map Polynomial.C from rfl,pCoeff_mul_one,hU₁,hU₀,Matrix.mul_zero,add_zero]
    exact hJet p u hu

#print axioms actual_vertical_old_columns413
end RectangularH3.FortyEight.SmallWide
