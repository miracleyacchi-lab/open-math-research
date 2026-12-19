import CoreFanCert15W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 12 2 9 (by decide)

private def unselectedCol (ij : Unselected149 12 7 × Fin 2) : Fin 10 :=
  (@finProdFinEquiv 5 2) (⟨ij.1.val.val-7, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 15) (Unselected149 12 7 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0xf2afd216ba000fe17b918561bce192cdb3a4b4e4c8ec6b24c3f5661ae1f2f5c8aecd649fe71217520d710c2bc3144903c2f9a02ef7963fe30d73760e724f203bae5b80bdc8399d405d61c480a6af0595e60c2ef91560ae30757fb254bc5dff40bc706e91bc7d06346a2a5d3462d36236a690226e617c49585a57456f06, 10⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 5) (Fin 15) (ZMod 1009) := (⟨0x100000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000, 15⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 9) (Fin 12 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000, 24⟩ : CorePacked200).matrix i ((@finProdFinEquiv 12 2) j)
private def DR : Matrix (Fin 15) (Fin 15) (ZMod 1009) := (⟨0x70e762324a47cd9933a461875743c33bb738b5768bd1528a4b5d21434415d5dedfa21a794386222e68b04c86ac00f516524e640b9eef355b0e8a2f57c8a789c1834b062a3d4fb2daa19bf4d865942bfc1d116293c682a847396aad3f0cc1a0e78b45d830f0b2361aae87bc4c33a173745816f4f589660a2d574e9515cb079582aa3ea1a92c1514135617a41781368e0bf6abd5572a3b97a5f0888be442f85bb2e638f8c7f07226c5734e89950832d2881e69b185cd7971cba1d98bd8c3e414276e2229bd14557e8cc87727ebf4453523a5c9058a5bea2f3831070a23607889f73228a798a8ad8e5eb0caa843f8c730c97657cc91a6b0098e50fcdb0840b230c43a6fce1e2470b23732681045cb6bf49cd1cad9fd6beb038ea, 15⟩ : CorePacked200).matrix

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
end RectangularH3.FortyEight.SmallWide.Certificate15W200
