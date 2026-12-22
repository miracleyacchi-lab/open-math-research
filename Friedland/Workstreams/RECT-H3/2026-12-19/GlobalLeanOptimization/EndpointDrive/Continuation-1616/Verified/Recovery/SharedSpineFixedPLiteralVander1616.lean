import SharedSpineFixedPLiteralCoordinate1616

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module

/-- The scalar row calculation underlying the literal directness proof. -/
theorem batch_literal_vandermonde_coefficients1616
    {K : Type} [Field K] {t : ℕ} (lam : Fin t → K)
    (hlam : Function.Injective lam) (co : Fin t → K)
    (h : ∀ j : Fin t, (∑ i, co i * lam i ^ j.val) = 0) :
    ∀ i, co i = 0 := by
  classical
  have hm : IsUnit (Matrix.vandermonde lam) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hlam))
  have hi : LinearIndependent K ((Matrix.vandermonde lam).row) :=
    Matrix.linearIndependent_rows_of_isUnit hm
  have hz : ∑ i, co i • ((Matrix.vandermonde lam).row i) = 0 := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.row, Matrix.vandermonde_apply] using h j
  exact (Fintype.linearIndependent_iff.mp hi) co hz

#print axioms batch_literal_vandermonde_coefficients1616
end RectangularH3.SharedSpine
