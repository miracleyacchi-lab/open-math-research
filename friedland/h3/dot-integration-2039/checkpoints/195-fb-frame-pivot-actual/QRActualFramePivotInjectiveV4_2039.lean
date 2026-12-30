import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.PaperPencil
open Matrix
set_option Elab.async false
/-- A true nonzero square submatrix of a frame gives injectivity of
    that very frame. No independently chosen full-rank matrix assumed. -/
theorem qrActualFramePivotInjective2039 {E H:Type}
    [Fintype E] [Fintype H] [DecidableEq H]
    (F:Matrix E H ℂ) (row:H↪E) (pivot:(F.submatrix row _root_.id).det≠0):
    Function.Injective F.mulVec := by
  have hj:Function.Injective (F.submatrix row _root_.id).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr pivot))
  intro x y eq
  apply hj
  funext j
  exact congrFun eq (row j)

#print axioms qrActualFramePivotInjective2039
end RectangularH3.PaperPencil
