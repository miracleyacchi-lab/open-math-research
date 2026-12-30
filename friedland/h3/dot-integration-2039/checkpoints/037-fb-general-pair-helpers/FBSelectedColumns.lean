import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24
variable {K M N : Type*} [Field K] [Fintype M] [Fintype N] [DecidableEq N]

/-- An actual square selected column submatrix onto implies the literal
    whole radial matrix onto; extend chosen pivot coordinates by zero. -/
theorem onto_of_selected_columns (A : Matrix M N K) (p : M ↪ N)
    (onto : Function.Surjective (A.submatrix id p).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  intro y
  obtain ⟨x,hx⟩ := onto y
  refine ⟨∑ i, Pi.single (p i) (x i),?_⟩
  rw [Matrix.mulVec_sum]
  funext m
  simp only [Finset.sum_apply, Matrix.mulVec_single]
  have z := congrFun hx m
  simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using z

/-- For square matrices only: transpose also has full onto rank. -/
theorem transpose_onto_of_right_inverse [DecidableEq M] (A B : Matrix M M K)
    (inv : A*B=1) : Function.Surjective A.transpose.mulVec := by
  have sur : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨B,inv⟩
  have unitA := Matrix.mulVec_surjective_iff_isUnit.mp sur
  have unitD := (Matrix.isUnit_iff_isUnit_det A).mp unitA
  have unitT : IsUnit A.transpose.det := by simpa only [Matrix.det_transpose] using unitD
  exact Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr unitT)

#print axioms onto_of_selected_columns
#print axioms transpose_onto_of_right_inverse
end RectangularH3.FBOriginalV24
