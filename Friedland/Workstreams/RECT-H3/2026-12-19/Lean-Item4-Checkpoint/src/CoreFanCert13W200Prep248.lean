import CoreFanCert13W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate13W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 12 1 4 (by decide)

private def unselectedCol (ij : Unselected149 12 7 × Fin 2) : Fin 10 :=
  (@finProdFinEquiv 5 2) (⟨ij.1.val.val-7, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 15) (Unselected149 12 7 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0xf2afd216ba000fe17b918561bce192cdb3a4b4e4c8ec6b24c3f5661ae1f2f5c8aecd649fe71217520d710c2bc3144903c2f9a02ef7963fe30d73760e724f203bae5b80bdc8399d405d61c480a6af0595e60c2ef91560ae30757fb254bc5dff40bc706e91bc7d06346a2a5d3462d36236a690226e617c49585a57456f06, 10⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 5) (Fin 15) (ZMod 1009) := (⟨0x100000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000, 15⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 4) (Fin 12 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000010000000000000000000000000000000040000000000000000000000000000000100000000000000000000, 12⟩ : CorePacked200).matrix i ((@finProdFinEquiv 12 1) j)
private def DR : Matrix (Fin 8) (Fin 8) (ZMod 1009) := (⟨0x804b534cce3f8bd98a8829c7777c732b75f152ae3ed9754629ec44f49289f0ad874e2b32c67dc95111bc92803eaaf7e382d7dd089af44a942527874ea89c54f3172cf3b0e1b10ef32442cf5b2045c79b, 8⟩ : CorePacked200).matrix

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
end RectangularH3.FortyEight.SmallWide.Certificate13W200
