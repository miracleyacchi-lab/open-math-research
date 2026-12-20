import FiveCorePhysicalPairFinite

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

/-- The first three ORIGINAL selected row images, with their literal
local column labels. No change of source or target chart. -/
def physicalFirstThreeRows {K : Type*}
    (F : Matrix (Fin H) (Fin 6 × Fin B) K) :
    Matrix (Fin H) (Fin 3 × Fin B) K :=
  F.submatrix id (fun (i,j) => (Fin.castLE (by decide : 3 ≤ 6) i,j))

theorem physical_onto_of_square_columns {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℂ) (col : I → J) (h : (A.submatrix id col).det ≠ 0) :
    Function.Surjective A.mulVec := by
  have hB : Function.Surjective (A.submatrix id col).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have hA : Function.Injective Aᵀ.mulVec := by
    apply original_injective_of_submatrix Aᵀ col (Equiv.refl I)
    change Function.Injective (A.submatrix id col)ᵀ.mulVec
    exact physical_inj_of_transpose_surj _ (by simpa only [transpose_transpose] using hB)
  simpa only [transpose_transpose] using physical_transpose_surj_of_inj Aᵀ hA

theorem physical_onto_smul {I J : Type*} [Fintype J]
    (A : Matrix I J ℂ) (d : ℂ) (hd : d ≠ 0)
    (hA : Function.Surjective A.mulVec) :
    Function.Surjective (d • A).mulVec := by
  intro v
  obtain ⟨u,hu⟩ := hA (d⁻¹ • v)
  refine ⟨u,?_⟩
  rw [Matrix.smul_mulVec,hu,smul_smul,mul_inv_cancel₀ hd,one_smul]

#print axioms physical_onto_of_square_columns
end RectangularH3.FiveCorePoles.Cotangent
