import JointRowsG59
import Mathlib.Data.Matrix.Block
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

omit [Fintype I] in
/-- Actual square pair test: high difference columns, receiver difference
columns, and the crossed derivative columns. Once the high target is
solved, its kernel can be used to fill the one missing receiver row. -/
theorem pair_block_surj (H : Matrix I J ℂ) (R : Matrix K L ℂ) (C : Matrix K J ℂ)
    (hH : Function.Surjective H.mulVec)
    (u : J → ℂ) (hu : H.mulVec u = 0)
    (hR : Module.finrank ℂ ((K → ℂ) ⧸ LinearMap.range R.mulVecLin) = 1)
    (f : (K → ℂ) →ₗ[ℂ] ℂ) (hf : ∀ w, f (R.mulVec w) = 0)
    (hcross : f (C.mulVec u) ≠ 0) :
    Function.Surjective (Matrix.fromBlocks H (0 : Matrix I L ℂ) C R).mulVec := by
  classical
  let S := LinearMap.range R.mulVecLin
  have hsub : S ≤ LinearMap.ker f := by
    rintro x ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (hf v)
  have hf' : Function.Surjective f := by
    intro x
    refine ⟨(x/f (C.mulVec u)) • C.mulVec u,?_⟩
    rw [map_smul,smul_eq_mul,mul_comm,mul_div_cancel₀ _ hcross]
  have ha := S.finrank_quotient_add_finrank
  have hb := LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank ℂ ((K → ℂ) ⧸ S) = 1 at hR
  rw [hR] at ha
  rw [LinearMap.range_eq_top.2 hf',finrank_top,Module.finrank_self] at hb
  have hs : S = LinearMap.ker f := Submodule.eq_of_le_of_finrank_le hsub (by omega)
  intro T
  obtain ⟨v,hv⟩ := hH (fun i => T (.inl i))
  let x := (f (fun k => T (.inr k)) - f (C.mulVec v))/f (C.mulVec u)
  let src := v + x • u
  have hr : (fun k => T (.inr k)) - C.mulVec src ∈ S := by
    rw [hs,LinearMap.mem_ker,map_sub]
    have hx : x * f (C.mulVec u) = f (fun k => T (.inr k)) - f (C.mulVec v) := by
      exact div_mul_cancel₀ _ hcross
    change f (fun k => T (.inr k)) - f (C.mulVecLin (v + x • u)) = 0
    rw [map_add,map_smul,map_add,map_smul,smul_eq_mul]
    change f (fun k => T (.inr k)) - (f (C.mulVec v) + x*f (C.mulVec u)) = 0
    rw [hx]
    ring
  obtain ⟨w,hw⟩ := hr
  refine ⟨Sum.elim src w,?_⟩
  rw [Matrix.fromBlocks_mulVec]
  funext j
  cases j with
  | inl j =>
    have hh : H.mulVec src = H.mulVec v := by
      change H.mulVecLin (v + x • u) = H.mulVecLin v
      rw [map_add,map_smul,show H.mulVecLin u = 0 from hu,smul_zero,add_zero]
    simpa using (congrFun (hh.trans hv) j)
  | inr j =>
    have hh := congrFun hw j
    change R.mulVec w j = T (.inr j) - C.mulVec src j at hh
    simp [hh]
#print axioms pair_block_surj
end
end RectangularH3.G59
