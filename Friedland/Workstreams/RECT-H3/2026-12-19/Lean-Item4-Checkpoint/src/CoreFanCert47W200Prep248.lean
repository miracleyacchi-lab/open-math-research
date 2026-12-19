import CoreFanCert47W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate47W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 17 1 7 (by decide)

private def unselectedCol (ij : Unselected149 17 9 × Fin 1) : Fin 8 :=
  (@finProdFinEquiv 8 1) (⟨ij.1.val.val-9, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 10) (Unselected149 17 9 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x9cb058470a01f4c7091bbe6a8540aa8db20c82ccd7c5673a83c9b151f140b98e87b804c060c9b99887f6e2277c063eb510e736fb805173575718f27af5757ef7e67ae190dd343b4e13e5362d60f02ad6, 8⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 2) (Fin 10) (ZMod 1009) := (⟨0x400000000000000000000000000100000000000000000000, 10⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 7) (Fin 17 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x10000000000000000000000000000000000000000000010000000000000000000000000000000000000000000010000000000000000000000000000000000000000000010000000000000000000000000000000000000000000010000000000000000000000000000000000000000000010000000000000000000000000000000000000000000010000000000000000000000000, 17⟩ : CorePacked200).matrix i ((@finProdFinEquiv 17 1) j)
private def DR : Matrix (Fin 10) (Fin 10) (ZMod 1009) := (⟨0x584f6e2ae56b1ee4c19fb47d6d400001849b6af757829db64b20e72cb76ed9f2e26dde5ebb359da578886b64ceace716129ddf07687e036b8b3c1ca462018437ee52ed448e9c2f58fafe86891351692f8ca82788a66c466c7e50d008f81fc3b20d7ab156a96fe5fa8426d970204d6e28e9027fa069e8da976b0bb8d591, 10⟩ : CorePacked200).matrix

abbrev U := unselectedCore157 (k := 9) x y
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
end RectangularH3.FortyEight.SmallWide.Certificate47W200
