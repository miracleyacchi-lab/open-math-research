import CoreFanAffineCoordinates200
import Mathlib.Data.Complex.Basic

/-! A single spanning witness gives a nonzero gate for any affine
coordinate chart through it, without extracting a large selected minor.
It suffices to compose with one literal right inverse of the base map. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {Y Q I : Type*} [Fintype Y] [DecidableEq Y]
  [Fintype Q] [DecidableEq Q] [Fintype I]

theorem core_fan_affine_span258 (A : Matrix Q I ℂ)
    (delta : Q → I → (Y → ℂ) →ₗ[ℂ] ℂ)
    (hA : Function.Surjective A.mulVec) :
    ∃ P : MvPolynomial Y ℂ, P ≠ 0 ∧
      ∀ y : Y → ℂ, eval y P ≠ 0 →
        Function.Surjective (Matrix.of (fun i j => A i j + delta i j y)).mulVec := by
  obtain ⟨J,hJ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  let M : Matrix Q I (MvPolynomial Y ℂ) :=
    Matrix.of (fun i j => C (A i j) + coreCoordPoly200 (delta i j))
  let W : Matrix I Q (MvPolynomial Y ℂ) := J.map C
  let P := (M*W).det
  have hM (y : Y → ℂ) : M.map (eval y) = Matrix.of (fun i j => A i j+delta i j y) := by
    ext i j
    simp only [M,Matrix.map_apply,Matrix.of_apply,map_add,eval_C,core_coord_eval200]
  have hW (y : Y → ℂ) : W.map (eval y) = J := by
    ext i j
    simp only [W,Matrix.map_apply,eval_C]
  have ev (y : Y → ℂ) :
      eval y P = (Matrix.of (fun i j => A i j+delta i j y)*J).det := by
    change eval y (M*W).det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hM,hW]
  have he : eval (0 : Y → ℂ) P = 1 := by
    rw [ev]
    have hz : Matrix.of (fun i j => A i j + delta i j 0) = A := by
      ext i j
      simp
    rw [hz,hJ,Matrix.det_one]
  refine ⟨P,fun hz => ?_,?_⟩
  · rw [hz,map_zero] at he
    exact zero_ne_one he
  · intro y hy a
    rw [ev] at hy
    have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy))
    obtain ⟨u,hu⟩ := hs a
    exact ⟨J.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

#print axioms core_fan_affine_span258
end
end RectangularH3.FortyEight.SmallWide
