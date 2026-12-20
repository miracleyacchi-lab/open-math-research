import G29TwoBankReadback

namespace RectangularH3.External.G29

open Matrix
open scoped BigOperators Matrix

theorem last_hole_kernel_span {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n+1)) K) (v : Fin (n+1) → K)
    (hdet : (A.submatrix id Fin.castSucc).det ≠ 0)
    (hv : A.mulVec v = 0) (hN : v (Fin.last n) = 1) :
    ∀ u, A.mulVec u = 0 → ∃ t : K, u = t • v := by
  intro u hu
  let t := u (Fin.last n)
  let w := u-t • v
  have hlast : w (Fin.last n) = 0 := by simp [w,t,hN]
  have hz : A.mulVec w = 0 := by
    rw [show w=u-t • v from rfl,Matrix.mulVec_sub,Matrix.mulVec_smul,hu,hv,smul_zero,sub_zero]
  have hres : (A.submatrix id Fin.castSucc).mulVec (w ∘ Fin.castSucc) = 0 := by
    funext i
    have hi := congrFun hz i
    rw [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_castSucc] at hi
    rw [hlast,mul_zero,add_zero] at hi
    exact hi
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hrestrict : w ∘ Fin.castSucc = 0 := hinj (hres.trans (Matrix.mulVec_zero _).symm)
  have hw : w = 0 := by
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hrestrict j) i
  exact ⟨t,sub_eq_zero.mp hw⟩

#print axioms last_hole_kernel_span
end RectangularH3.External.G29
