import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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
  classical
  intro v
  obtain ⟨w, hw⟩ := hB v
  refine ⟨fun j => ∑ k, if col k = j then w k else 0, ?_⟩
  funext i
  rw [← hw]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (col k)]
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · intro hno
    exact (hno (Finset.mem_univ _)).elim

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
