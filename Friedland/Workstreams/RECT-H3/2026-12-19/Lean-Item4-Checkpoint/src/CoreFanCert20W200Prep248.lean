import CoreFanCert20W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate20W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 14 1 5 (by decide)

private def unselectedCol (ij : Unselected149 14 8 × Fin 1) : Fin 6 :=
  (@finProdFinEquiv 6 1) (⟨ij.1.val.val-8, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 9) (Unselected149 14 8 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x6dcb283daa63123a6fd88fae766c3ae25f70d8708090ee3d985bd530db894cf625b5c1d871dc05ecc7db8736b5, 6⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 3) (Fin 9) (ZMod 1009) := (⟨0x100000000000000000000000010000000000000000000000001000000000000000, 9⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 5) (Fin 14 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x40000000000000000000000000000000000001000000000000000000000000000000000000040000000000000000000000000000000000001000000000000000000000000000000000000040000000000000000000000, 14⟩ : CorePacked200).matrix i ((@finProdFinEquiv 14 1) j)
private def DR : Matrix (Fin 9) (Fin 9) (ZMod 1009) := (⟨0x36aebd544c67e66f8663a3b9c1b9262378950a06b016c6a63a72789d2817df31bf368416810155ce2127491fc4cf84cfdf133d57fa2de2651d81ea8718b57603b8622de246c429f7d4ad8c6fa3be9a5a863410b36400a14db76b8104b2902cfd0bed2c537c1, 9⟩ : CorePacked200).matrix

abbrev U := unselectedCore157 (k := 8) x y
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
end RectangularH3.FortyEight.SmallWide.Certificate20W200
