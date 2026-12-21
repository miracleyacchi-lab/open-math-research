import D8MarkNormKernel3771445
import D8GaleFactored1422

namespace RectangularH3.Case3aD8Gale
open Gale Matrix MarkNorm3771422
open scoped BigOperators
set_option maxRecDepth 30000

theorem actual_mark377_arm_containment1445 (z : Fin 57 → GaleF1422)
    (hz : armsZero1422 x y (e8 (.inl 2)) (fun j i => Matrix.mulVec N1422 z (j,i))) :
    ∃ w, z = Matrix.mulVec (sharedH1422 (.inl 2)) w := by
  have he : e8 (.inl 2) = (377 : Fin 437) := by decide +kernel
  rw [he] at hz
  have hh : phys.mulVec z = 0 := by
    funext r
    change (∑ f, mark377Physical1422 (markRow r) f * z f) = 0
    cases hx : markRow r with
    | inl i =>
      have ha := hz.1 i.succ
      simp only [Matrix.mulVec, dotProduct, N1422] at ha
      simp only [mark377Physical1422, Sum.elim_inl]
      rw [← ha]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    | inr j =>
      have ha := hz.2 j.succ
      simp only [Matrix.mulVec, dotProduct, N1422] at ha
      simp only [mark377Physical1422, Sum.elim_inr]
      rw [← ha]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
  obtain ⟨w,hw⟩ := physical_mark377_kernel_containment1422 z hh
  exact ⟨w,hw.symm⟩

#print axioms actual_mark377_arm_containment1445
end RectangularH3.Case3aD8Gale
