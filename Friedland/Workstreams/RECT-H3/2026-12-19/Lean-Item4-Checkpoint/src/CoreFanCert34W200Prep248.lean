import CoreFanCert34W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate34W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 17 1 6 (by decide)

private def unselectedCol (ij : Unselected149 17 9 × Fin 1) : Fin 8 :=
  (@finProdFinEquiv 8 1) (⟨ij.1.val.val-9, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 11) (Unselected149 17 9 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x9cb058470a01f4c7091bbe6a8540aa8db20c82ccd7c5673a83c9b151f140b98e87b804c060c9b99887f6e2277c063eb510e736fb805173575718f27af5757ef7e67ae190dd343b4e13e5362d60f02ad6, 8⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 3) (Fin 11) (ZMod 1009) := (⟨0x100000000000000000000000000000100000000000000000000000000000100000000000000000000, 11⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 6) (Fin 17 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000000000000000000000000000, 17⟩ : CorePacked200).matrix i ((@finProdFinEquiv 17 1) j)
private def DR : Matrix (Fin 11) (Fin 11) (ZMod 1009) := (⟨0x20f54865a7224b79925a589302c0383c5b4ba5b2973ca6db207e97c27fd7d85ee71182e586ba57faa8e15e6e3ebd9215799a423d6a444323262a66d3c31effc1227d31473890e95a96c4df2c0565b38f32b7d41cb634c136a2eaf9c3d613bd30287dc15d676de01343acb959dab48aeabb4a37db2d00035cb0b88ea9300133aa9a2c2321d77a4b9ab2188a92f6566f15cbfa1f58b168280, 11⟩ : CorePacked200).matrix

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
end RectangularH3.FortyEight.SmallWide.Certificate34W200
