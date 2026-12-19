import CoreFanAffineMinor199
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Pi

/-! Give the selected-column minor on coordinates of the actual affine
graph, rather than invoking an unrelated polynomial gate. The zero
chart coordinate recovers precisely the literal seed minor. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
variable {K Y Q I : Type*} [Field K] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [DecidableEq Q]

noncomputable def coreCoordPoly200 (f : (Y → K) →ₗ[K] K) :
    MvPolynomial Y K :=
  ∑ j, C (f (Pi.single j 1)) * X j

theorem core_coord_eval200 (f : (Y → K) →ₗ[K] K) (y : Y → K) :
    eval y (coreCoordPoly200 f)=f y := by
  classical
  have hs : (∑ j, y j • Pi.single j (1:K)) = y := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply,Pi.single_apply,smul_eq_mul,apply_ite]
  calc
    eval y (coreCoordPoly200 f) = ∑ j, f (Pi.single j 1) * y j := by
      simp only [coreCoordPoly200,map_sum,map_mul,eval_C,eval_X]
    _ = f (∑ j, y j • Pi.single j 1) := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = f y := congrArg f hs

noncomputable def coreGraphMinor200 (A : Matrix Q I K)
    (delta : Q → I → (Y → K) →ₗ[K] K) (pick : Q ↪ I) : MvPolynomial Y K :=
  coreAffineMinor199 A (fun i j => coreCoordPoly200 (delta i j)) pick

theorem core_graph_minor_nonzero200 (A : Matrix Q I K)
    (delta : Q → I → (Y → K) →ₗ[K] K) (pick : Q ↪ I)
    (h : (A.submatrix id pick).det ≠ 0) : coreGraphMinor200 A delta pick ≠ 0 := by
  apply core_affine_minor_nonzero199 A _ pick 0 _ h
  intro i j
  rw [core_coord_eval200,map_zero]

theorem core_graph_minor_selected_onto200 [Fintype I] [DecidableEq I]
    (A : Matrix Q I K) (delta : Q → I → (Y → K) →ₗ[K] K) (pick : Q ↪ I)
    (y : Y → K) (h : eval y (coreGraphMinor200 A delta pick) ≠ 0) :
    Function.Surjective (Matrix.of (fun i j => A i j + delta i j y)).mulVec := by
  apply core_minor_full_onto199 _ pick
  rw [coreGraphMinor200,core_affine_minor_eval199] at h
  change (Matrix.of (fun i j => A i (pick j) + delta i (pick j) y)).det ≠ 0
  simpa only [Matrix.submatrix_apply,Matrix.of_apply,id_eq,core_coord_eval200] using h

#print axioms core_graph_minor_selected_onto200
end RectangularH3.FortyEight.SmallWide
