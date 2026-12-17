import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod

namespace RectangularH3.Second
open Matrix

/-- A certified square row minor is an injectivity witness for the complete
matrix; unchecked rows need not be evaluated at all. -/
theorem mulVec_injective_of_selected_minor143
    {K Rows Cols : Type*} [Field K] [Fintype Cols] [DecidableEq Cols]
    (A : Matrix Rows Cols K) (rows : Cols → Rows)
    (h : (A.submatrix rows id).det ≠ 0) :
    Function.Injective A.mulVec := by
  intro x y he
  apply Matrix.mulVec_injective_of_det_ne_zero h
  funext j
  exact congrFun he (rows j)

/-- The same route can use an explicit modular left inverse instead of
recomputing a determinant. -/
theorem mulVec_injective_of_selected_inverse143
    {K Rows Cols : Type*} [Field K] [Fintype Cols] [DecidableEq Cols]
    (A : Matrix Rows Cols K) (rows : Cols → Rows) (B : Matrix Cols Cols K)
    (h : B * A.submatrix rows id = 1) :
    Function.Injective A.mulVec := by
  intro x y he
  have hminor : (A.submatrix rows id).mulVec x = (A.submatrix rows id).mulVec y := by
    funext j
    exact congrFun he (rows j)
  have hp := congrArg B.mulVec hminor
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.one_mulVec] at hp
  exact hp

#print axioms mulVec_injective_of_selected_minor143
#print axioms mulVec_injective_of_selected_inverse143
end RectangularH3.Second
