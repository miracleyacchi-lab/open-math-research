import SixOneBinDivisibility133
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A fixed surjective limit remains surjective at at least one nonzero
affine parameter. One determinant polynomial after composing with a fixed
right inverse handles all receiver equations simultaneously. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped Matrix
open Polynomial Matrix
noncomputable section
variable {F U V : Type*} [Field F] [Infinite F]
variable [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem exists_nonzero_affine_surj (A B : U →ₗ[F] V) (hA : Function.Surjective A) :
    ∃ η : F, η≠0 ∧ Function.Surjective (A+η • B) := by
  classical
  obtain ⟨S,hS⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  let b := Module.finBasis F V
  let M := LinearMap.toMatrix b b (B.comp S)
  let N := Matrix.of fun i j => C ((1 : Matrix _ _ F) i j) + X*C (M i j)
  have eN (η : F) : evalMatrix η N = 1 + η • M := by
    ext i j
    change (C ((1:Matrix _ _ F) i j)+X*C (M i j)).eval η =
      (1 : Matrix _ _ F) i j+η*M i j
    rw [eval_add,eval_C,eval_mul,eval_X,eval_C]
  have h0 : N.det.eval 0=1 := by rw [eval_detMatrix,eN,zero_smul,add_zero,Matrix.det_one]
  have hne : N.det≠0 := by
    intro h
    rw [h,eval_zero] at h0
    exact zero_ne_one h0
  have hval : ∃ η, (X*N.det).eval η≠0 := by
    by_contra! hk
    exact (mul_ne_zero X_ne_zero hne) (Polynomial.zero_of_eval_zero _ hk)
  obtain ⟨η,hη⟩ := hval
  rw [eval_mul,eval_X,eval_detMatrix,eN] at hη
  refine ⟨η,(mul_ne_zero_iff.mp hη).1,?_⟩
  let E := (A+η • B).comp S
  have hM : LinearMap.toMatrix b b E=1+η • M := by
    simp [E,LinearMap.add_comp,LinearMap.smul_comp,hS,M]
  have hEd : E.det≠0 := by
    rw [← LinearMap.det_toMatrix b,hM]
    exact (mul_ne_zero_iff.mp hη).2
  have hi : Function.Injective E := LinearMap.ker_eq_bot.mp
    (by simpa only [not_not] using (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hEd))
  have hs := LinearMap.surjective_of_injective hi
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨S x,hx⟩

#print axioms exists_nonzero_affine_surj
end
end RectangularH3.FirstAxes.SixOne
