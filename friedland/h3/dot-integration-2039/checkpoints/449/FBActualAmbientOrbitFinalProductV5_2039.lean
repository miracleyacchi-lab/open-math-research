import Mathlib.Data.Complex.Basic
import FBActualAmbientOrbitClosureReadMV7_2039
import FBActualAmbientOrbitClosureReadP0V9_2039
import FBActualAmbientOrbitClosureReadP1V11_2039
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false
theorem fbProductActualReindexed {U W E J:Type*} [Fintype U] [Fintype W]
    (e:U≃W) (Q:Matrix E U ℂ) (M:Matrix W J ℂ) (i:E) (j:J) (f:U→ℂ)
    (h:∀ u,M (e u) j=f u):
    (Q.submatrix id e.symm*M) i j=∑ u:U,Q i u*f u := by
  change (∑ w:W,Q i (e.symm w)*M w j)=_
  rw [←Equiv.sum_comp e (fun w=>Q i (e.symm w)*M w j)]
  simp only [Equiv.symm_apply_apply,h]

/-- In particular the literal coordinate representative column is just
    evaluation of that one original Cartesian cell. -/
theorem fbProductCoordinateCell {U W E J:Type*} [Fintype U] [Fintype W] [DecidableEq U]
    (e:U≃W) (Q:Matrix E U ℂ) (M:Matrix W J ℂ) (i:E) (j:J) (cell:U)
    (h:∀u,M (e u) j=if u=cell then 1 else 0):
    (Q.submatrix id e.symm*M) i j=Q i cell := by
  rw [fbProductActualReindexed e Q M i j _ h,Finset.sum_eq_single cell]
  · simp
  · intro u _ ne;simp [ne]
  · simp
#check @fbProductActualReindexed
#print axioms fbProductActualReindexed
#check @fbProductCoordinateCell
#print axioms fbProductCoordinateCell
end RectangularH3.PaperPencil
