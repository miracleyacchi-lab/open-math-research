import GridBase
namespace RectangularH3.WidthStep
open MvPolynomial Matrix
open scoped BigOperators

/-- Actual finite common-open consumer on a single raw polynomial space.
Each local witness gives a polynomial determinant via a constant right inverse.
The product selects all row conditions and the old-space condition together. -/
theorem common_surjective1140 {K V : Type*} [Fintype K] {I J : K → Type*}
    [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec) :
    ∃ x : V → ℂ, ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose x hx using h
  choose B hB using fun k => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (hx k)
  let P (k : K) := (M k * (B k).map (C : ℂ →+* MvPolynomial V ℂ)).det
  have hEval (k : K) (z : V → ℂ) :
      eval z (P k) = (((M k).map (eval z)) * B k).det := by
    have hb : ((B k).map (C : ℂ →+* MvPolynomial V ℂ)).map (eval z)=B k := by
      ext i j
      simp [Matrix.map_apply]
    dsimp only [P]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hb]
  have hP (k : K) : P k ≠ 0 := by
    intro h0
    have hn : eval (x k) (P k) = 1 := by rw [hEval,hB,Matrix.det_one]
    rw [h0,map_zero] at hn
    exact zero_ne_one hn
  let Q : MvPolynomial V ℂ := ∏ k, P k
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP i
  obtain ⟨v,hv⟩ := ResearchVerification.Friedland.BoundedGrid.Grid.nonvanishing Q Q.totalDegree hQ le_rfl
  let z : V → ℂ := fun i => ((v i).val : ℂ)
  have hz : eval z Q ≠ 0 := hv
  refine ⟨z,?_⟩
  intro k
  have hzP : eval z (P k) ≠ 0 := by
    change eval z (∏ k, P k) ≠ 0 at hz
    rw [map_prod] at hz
    exact Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ _)
  rw [hEval] at hzP
  have hsur : Function.Surjective (((M k).map (eval z)) * B k).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hzP))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨(B k).mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

#print axioms common_surjective1140
end RectangularH3.WidthStep
