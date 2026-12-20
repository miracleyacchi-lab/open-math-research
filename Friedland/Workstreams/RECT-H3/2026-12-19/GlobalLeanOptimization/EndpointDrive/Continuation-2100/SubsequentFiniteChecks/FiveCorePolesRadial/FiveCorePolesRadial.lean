import FiveCorePolesQuotient

namespace RectangularH3.FiveCorePoles
open Matrix

/-- A selected column certificate for the original radial product matrix
makes its transpose an injective parametrization of the actual radial span. -/
theorem radial_injective_of_mod_cols {I J : Type*}
    [Fintype I] [DecidableEq I]
    (A : Matrix I J ℤ) (cols : I → J) (B : Matrix I I (ZMod 1009))
    (h : B * (A.map (Int.castRingHom (ZMod 1009))).submatrix id cols = 1) :
    Function.Injective (overC Aᵀ).mulVec := by
  let M := (A.map (Int.castRingHom (ZMod 1009))).submatrix id cols
  have h' : M * B = 1 := mul_eq_one_comm.mp h
  have ht := congrArg Matrix.transpose h'
  rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
  apply injective_int_cotangent_of_mod_rows Aᵀ cols Bᵀ
  exact ht

#print axioms radial_injective_of_mod_cols
end RectangularH3.FiveCorePoles
