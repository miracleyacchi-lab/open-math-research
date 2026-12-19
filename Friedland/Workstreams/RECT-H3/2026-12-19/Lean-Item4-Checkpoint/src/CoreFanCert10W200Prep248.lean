import CoreFanCert10W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate10W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 12 1 4 (by decide)

private def unselectedCol (ij : Unselected149 12 7 × Fin 1) : Fin 5 :=
  (@finProdFinEquiv 5 1) (⟨ij.1.val.val-7, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 8) (Unselected149 12 7 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x2757feae3977a501fea6fdd0dcee9e66297e362a1e642df1461a8151f425436, 5⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 3) (Fin 8) (ZMod 1009) := (⟨0x4000000000000000000000100000000000000000000004000000000000, 8⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 4) (Fin 12 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000010000000000000000000000000000000040000000000000000000000000000000100000000000000000000, 12⟩ : CorePacked200).matrix i ((@finProdFinEquiv 12 1) j)
private def DR : Matrix (Fin 8) (Fin 8) (ZMod 1009) := (⟨0x6dd7568e555be7cb732ad34dab7f34b9c0c54830a0f896bdd037a71997b475e5ccd01f5961219952d3e4b2f84c979d52d3098974bf6cf4ea1494196231aff7a628c82b5806c8d51a8bad7195f09e3bda, 8⟩ : CorePacked200).matrix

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
end RectangularH3.FortyEight.SmallWide.Certificate10W200
