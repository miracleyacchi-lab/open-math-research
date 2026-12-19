import CoreFanStablePivot223
import SmallWideCoreModularKernel157

/-! A lifted numerical certificate gives the whole quotient-kernel frame,
not just some annihilating columns. This is the identification required
before transporting ordered-rectangle rank. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Module
open RectangularH3.SmallWide.RepChart153

variable {I N J : Type*} [Fintype I] [Fintype N] [Fintype J]
  [DecidableEq I]
variable {r : ℕ} [Fact r.Prime]

theorem core_lifted_frame_exact225 (D : Matrix I N ℤ) (e : N ≃ I ⊕ J)
    (F : Matrix N J ℤ) (hDF : D*F=0)
    (hP : (pivotLeft (D.map (Int.castRingHom (ZMod r))) e).det ≠ 0)
    (hmod : Function.Injective (F.map (Int.castRingHom (ZMod r))).mulVec) :
    Function.Injective (F.map (Int.castRingHom ℂ)).mulVec ∧
      (F.map (Int.castRingHom ℂ)).mulVecLin.range =
      (D.map (Int.castRingHom ℂ)).mulVecLin.ker := by
  classical
  let A := D.map (Int.castRingHom ℂ)
  let B := F.map (Int.castRingHom ℂ)
  have hB := int_injective_of_mod_injective157 F hmod (K := ℂ)
  obtain ⟨hC, hr⟩ := rawKernelFrame_exact A e (core_pivot_nonzero_of_mod223 D e hP)
  change Function.Injective B.mulVec ∧ B.mulVecLin.range = A.mulVecLin.ker
  refine ⟨hB, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · have hab : A*B=0 := by
      unfold A B
      rw [← Matrix.map_mul, hDF]
      ext i j
      simp
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    change A.mulVec (B.mulVec u) = 0
    rw [Matrix.mulVec_mulVec,hab,Matrix.zero_mulVec]
  · rw [← hr,LinearMap.finrank_range_of_inj (f := B.mulVecLin) hB,
      LinearMap.finrank_range_of_inj (f := (rawKernelFrame A e).mulVecLin) hC]

#print axioms core_lifted_frame_exact225
end RectangularH3.FortyEight.SmallWide
