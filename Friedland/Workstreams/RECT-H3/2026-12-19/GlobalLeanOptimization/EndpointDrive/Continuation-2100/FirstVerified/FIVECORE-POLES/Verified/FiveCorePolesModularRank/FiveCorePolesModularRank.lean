import ModularLift
import Mathlib.Data.Complex.Basic

namespace RectangularH3.FiveCorePoles

/-- The supplied certificate certifies the selected *integer* rows after
reduction. In characteristic zero the full original matrix is injective.
No map from the coefficient field of the certificate to ℂ is used. -/
theorem injective_int_cotangent_of_mod_rows
    {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (rows : J → I) (inv : Matrix J J (ZMod 1009))
    (h : inv * (A.map (Int.castRingHom (ZMod 1009))).submatrix rows id = 1) :
    Function.Injective (A.map (Int.castRingHom ℂ)).mulVec := by
  let M : Matrix J J ℤ := A.submatrix rows id
  have hM : inv * M.map (Int.castRingHom (ZMod 1009)) = 1 := h
  have hmod : (M.map (Int.castRingHom (ZMod 1009))).det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hM
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at he
    let _ : Nontrivial (ZMod 1009) := ZMod.nontrivial_iff.mpr (by decide)
    exact zero_ne_one he
  have hc := int_det_nonzero_of_mod (F := ℂ) M hmod
  have hh := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hc))
  intro x y hxy
  apply hh
  funext i
  exact congrFun hxy (rows i)

#print axioms injective_int_cotangent_of_mod_rows
end RectangularH3.FiveCorePoles
