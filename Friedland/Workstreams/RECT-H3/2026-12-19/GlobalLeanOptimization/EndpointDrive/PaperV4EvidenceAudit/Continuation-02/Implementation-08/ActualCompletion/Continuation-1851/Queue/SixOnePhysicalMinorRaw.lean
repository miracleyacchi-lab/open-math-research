import SixOneRawEvenWeights
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
open scoped BigOperators

theorem physicalMinor_to_common_raw {V R C : Type*} [Fintype R] [DecidableEq R]
    (M : Matrix R C (MvPolynomial V ℂ)) (A : Matrix R C ℂ) (x : V → ℂ)
    (columns : R → C) (scale : C → ℂ)
    (h : M.map (eval x) = fun i j => scale j * A i j)
    (hs : ∀ i, scale (columns i) ≠ 0)
    (ha : (A.submatrix id columns).det ≠ 0) :
    (M.submatrix id columns).det ≠ 0 := by
  have he : (M.submatrix id columns).map (eval x) =
      A.submatrix id columns * Matrix.diagonal (scale ∘ columns) := by
    ext i j
    rw [← Matrix.submatrix_map,h, Matrix.mul_diagonal]
    exact mul_comm _ _
  intro hz
  have hv := congrArg (eval x) hz
  rw [RingHom.map_det,RingHom.mapMatrix_apply,he,Matrix.det_mul,Matrix.det_diagonal,map_zero] at hv
  exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ => hs i) hv

end RectangularH3.FirstAxes.SixOne
