import CoreFanCert07W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate07W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 9 2 7 (by decide)

private def unselectedCol (ij : Unselected149 9 6 × Fin 1) : Fin 3 :=
  (@finProdFinEquiv 3 1) (⟨ij.1.val.val-6, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 5) (Unselected149 9 6 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x3702b8915f6a966fb86154d, 3⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 2) (Fin 5) (ZMod 1009) := (⟨0x40000000000000040000000, 5⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 7) (Fin 9 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000004000000000000000000000000000, 18⟩ : CorePacked200).matrix i ((@finProdFinEquiv 9 2) j)
private def DR : Matrix (Fin 11) (Fin 11) (ZMod 1009) := (⟨0x3e6ed17b05957c4d3fe40812efd0ab994a0c25f8a03bafee5bd28929ce55c2349ecb65757d30b992cb5a1f257c223d16ff4b0fe76d76f089b98ce470365a66c0b11d7ec8a5c02bf31369531ff46f62a1cb81edaec8b040371194d847596904afad74ab693957d34e2cee1555e8caf8d24175d3738d5dc85cf3f50189e27d76875087d11bb52486241227972b73a8cfde613de1324369361, 11⟩ : CorePacked200).matrix

abbrev U := unselectedCore157 (k := 6) x y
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
end RectangularH3.FortyEight.SmallWide.Certificate07W200
