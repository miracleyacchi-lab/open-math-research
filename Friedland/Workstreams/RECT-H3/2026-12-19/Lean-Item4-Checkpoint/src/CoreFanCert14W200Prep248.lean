import CoreFanCert14W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate14W200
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
private def DR : Matrix (Fin 15) (Fin 15) (ZMod 1009) := (⟨0xa21c7784b3926c5a16771be43e00513b836dfca23b9bf7ace8c7de0f7d4cfe7b1a2f4b1e7b82cb177334e4ea5da3cdd73b2eedf356e43f27a6515133cac0f4b06f04cb92c8ac4d06995887b05b8c64aa977063f1c9fac744231c142878a83324bdbce30198678a5c197b305d955d5cc2b5d746f49b63db9fdde6dbe51c02a2345b2ac90debb5de7cbcb76cb3862ad0c150cf05a9d8a5a36a247a20b51b42ca81f5061eb32cefb127585dfe95ed54e7c0fc2538355400ca58738819fe5a23e310d8f2796e4c128ec91eef723d20c3bcf5706a92745fa589e16b4d28f0257611c1316dc0c55f101cca3739c653764cfe36216537e4cfb466ba56b83f4f6a97ea963128a2dcc3e3b3ae88044b6c45e5facc9dd3be8351727d8ac9, 15⟩ : CorePacked200).matrix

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
end RectangularH3.FortyEight.SmallWide.Certificate14W200
