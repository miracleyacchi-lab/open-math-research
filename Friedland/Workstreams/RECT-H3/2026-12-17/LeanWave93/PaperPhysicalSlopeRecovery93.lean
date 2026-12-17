import PaperRankMinor85
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The slopes on the selected physical support labels recover the entire
graph derivative. No new coefficient can be inserted off the pivot. -/
namespace RectangularH3.Paper
open Matrix
open scoped Matrix
variable {K I P R : Type*} [Field K] [Fintype P] [DecidableEq P]

theorem physical_slope_recovery93 (A : Matrix P I K) (e : P ↪ I)
    (h : (A.submatrix id e).det ≠ 0) (X : Matrix R P K) :
    ((X*A).submatrix id e)*(A.submatrix id e)⁻¹ = X := by
  have he : (X*A).submatrix id e = X*(A.submatrix id e) := by
    ext i j
    rfl
  rw [he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (Ne.isUnit h),Matrix.mul_one]

theorem physical_slope_injective93 (A : Matrix P I K) (e : P ↪ I)
    (h : (A.submatrix id e).det ≠ 0) :
    Function.Injective (fun X : Matrix R P K => X*A) := by
  intro X Y he
  change X*A=Y*A at he
  rw [← physical_slope_recovery93 A e h X, he,physical_slope_recovery93 A e h Y]

theorem physical_slope_rank93 [Fintype R] (A : Matrix P I K) (e : P ↪ I)
    (h : (A.submatrix id e).det ≠ 0) :
    ∃ L : Matrix R P K →ₗ[K] Matrix R I K,
      (∀ X, L X = X*A) ∧ Function.Injective L ∧
      Module.finrank K (LinearMap.range L) = Fintype.card R * Fintype.card P := by
  let L : Matrix R P K →ₗ[K] Matrix R I K :=
    { toFun := fun X => X*A
      map_add' := fun X Y => Matrix.add_mul X Y A
      map_smul' := fun a X => Matrix.smul_mul a X A }
  have hi : Function.Injective L := physical_slope_injective93 A e h
  refine ⟨L,fun _ => rfl,hi,?_⟩
  rw [LinearMap.finrank_range_of_inj hi]
  rw [Module.finrank_matrix, Module.finrank_self, mul_one]

#print axioms physical_slope_recovery93
#print axioms physical_slope_rank93
end RectangularH3.Paper
