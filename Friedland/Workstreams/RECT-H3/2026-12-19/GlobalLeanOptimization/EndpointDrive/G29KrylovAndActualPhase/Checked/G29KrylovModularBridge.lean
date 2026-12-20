import G29KrylovBezout
import ModularLift
import Mathlib.Data.Complex.Basic

namespace RectangularH3.Krylov
open Matrix

/-- A nonzero determinant of the scaled modular tape suffices; the argument
never treats integer lifts of modular scalars as a field morphism to ℂ. -/
theorem complex_transpose_surj_of_scaled_det {p n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (D : Fin n → ZMod p)
    (h : ((A.map (Int.castRingHom (ZMod p))) * diagonal D).det ≠ 0) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).transpose.mulVec := by
  rw [Matrix.det_mul] at h
  have h' : (A.map (Int.castRingHom ℂ)).det ≠ 0 :=
    RectangularH3.int_det_nonzero_of_mod _ (left_ne_zero_of_mul h)
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr h'

#print axioms complex_transpose_surj_of_scaled_det
end RectangularH3.Krylov
