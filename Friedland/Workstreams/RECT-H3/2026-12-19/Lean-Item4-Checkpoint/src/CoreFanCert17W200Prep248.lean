import CoreFanCert17W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate17W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 12 2 9 (by decide)

private def unselectedCol (ij : Unselected149 12 7 × Fin 1) : Fin 5 :=
  (@finProdFinEquiv 5 1) (⟨ij.1.val.val-7, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 7) (Unselected149 12 7 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x2757feae3977a501fea6fdd0dcee9e66297e362a1e642df1461a8151f425436, 5⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 2) (Fin 7) (ZMod 1009) := (⟨0x400000000000000000004000000000000, 7⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 9) (Fin 12 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000, 24⟩ : CorePacked200).matrix i ((@finProdFinEquiv 12 2) j)
private def DR : Matrix (Fin 15) (Fin 15) (ZMod 1009) := (⟨0x1b896a07cd91674b77369d4ccef4e66e7db6abd393d910dc6e4ec1a54e0856e77b0523b751ec332132f0b7af3050c453a4ec1499b3ed5af7a6cfcb36e15a1eb024eff4654a2773c403c2190dfe2256b7e01120ea463e6d1598c6fca79aa16df20f121e2fdc1a9389dea3cadba33db5b5e6bb4f80433f0c4054feef54a75378c8297f615c9503a235528a2cb9128c39e763602b2cdd4b6cf9522f9318a10400a3c57e95d908f015722a8396531dc3c1afcbcdc9dcab21c9c63cb3653d49f288984c700a0f26a8db76355898f5014c28601194323642cc0ecc799727b33d002b59beac3ee4b1f4691d89b2ee32a42c5ea17486fba0451431dc35bc0ff61a456a14237411d0a289d1e6d39e8cd7192005b4b56b9358940b9d9a6da, 15⟩ : CorePacked200).matrix

abbrev U := unselectedCore157 (k := 7) x y
abbrev D := target.map (Int.castRingHom (ZMod 1009))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem preconditions248 :
    (pivotLeft D e).det ≠ 0 ∧
    D*F = 0 ∧
    Function.Surjective U.mulVec ∧
    Function.Injective J.mulVec ∧
    U*J = 0 ∧
    Function.Injective F.mulVec := by
  have hpR : pivotLeft D e * DR = 1 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hp : (pivotLeft D e).det ≠ 0 := by
    have hu := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨DR,hpR⟩)
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hF : D*F = 0 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hU : Function.Surjective U.mulVec := by
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨UR,?_⟩
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hJ0 : U*J = 0 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hJ1 : JL*J = 1 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hJ : Function.Injective J.mulVec := by
    intro u v eq
    have hh := congrArg JL.mulVec eq
    simpa only [Matrix.mulVec_mulVec,hJ1,Matrix.one_mulVec] using hh
  have hFL : FL*F = 1 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hFI : Function.Injective F.mulVec := by
    intro u v eq
    have hh := congrArg FL.mulVec eq
    simpa only [Matrix.mulVec_mulVec,hFL,Matrix.one_mulVec] using hh
  exact ⟨hp,hF,hU,hJ,hJ0,hFI⟩

#print axioms preconditions248
end RectangularH3.FortyEight.SmallWide.Certificate17W200
