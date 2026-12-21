import ContactOpen
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace RectangularH3.G29OneTarget

open Matrix

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I]

/-- Polynomial cofactor kernel columns of the actual projected donor bank
written as [A B], without an inverse in the raw entries. -/
theorem cleared_donor_kernel2258 (A : Matrix I I K) (B : Matrix I J K) (w : J → K) :
    A.mulVec (-(A.adjugate.mulVec (B.mulVec w))) + B.mulVec (A.det • w) = 0 := by
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, neg_add_cancel]

/-- At a nonzero pivot determinant the preceding cofactor columns
parameterize every actual kernel vector, not a vector in a different chart. -/
theorem cleared_donor_kernel_complete2258 (A : Matrix I I K) (B : Matrix I J K)
    (hA : A.det ≠ 0) (u : I → K) (v : J → K) (h : A.mulVec u + B.mulVec v = 0) :
    ∃ w : J → K, u = -(A.adjugate.mulVec (B.mulVec w)) ∧ v = A.det • w := by
  let w := A.det⁻¹ • v
  have hv : v = A.det • w := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hA, one_smul]
  use w
  refine ⟨?_,hv⟩
  apply (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)))
  have hh := cleared_donor_kernel2258 A B w
  rw [← hv] at hh
  exact add_right_cancel (h.trans hh.symm)

#print axioms cleared_donor_kernel2258
#print axioms cleared_donor_kernel_complete2258

end RectangularH3.G29OneTarget
