import CoreFanCert30W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate30W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 14 1 6 (by decide)

private def unselectedCol (ij : Unselected149 14 8 × Fin 2) : Fin 12 :=
  (@finProdFinEquiv 6 2) (⟨ij.1.val.val-8, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 17) (Unselected149 14 8 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0xe203858acbc50b68b0f56e0ea420a17a35149432202f87d6b90bfcb1ae152dc821ccef7d4585e5f5b478c8c36765e34d8d258a8f0784bddbb206b54d0a4a5b1baffc1e403e8bc97a81e6e2c3c17574f214d4934d144020aa799378c5a30153c029721e4bd85b07952274186aeb056bbc043cf2711e0b44da39da8715123de525ffcbd8dede22c06c45c24152faf4abf333b5a6883b1c9dc844e3c3ef843dc0b80c7684d63eec8a38ed4c3668bcaf551b5b5205f1, 12⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 5) (Fin 17) (ZMod 1009) := (⟨0x1000000000000000000000000000000000000000000001000000000000000000000000000000000000000000001000000000000000000000000000000000000000000001000000000000000000000000000000000000000000001000000000000000000000000000000, 17⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 6) (Fin 14 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000000000100000000000000000000000000000000000004000000000000000000000000000000000000100000000000000000000000000000000000004000000000000000000000000000000000000100000000000000000000, 14⟩ : CorePacked200).matrix i ((@finProdFinEquiv 14 1) j)
private def DR : Matrix (Fin 8) (Fin 8) (ZMod 1009) := (⟨0xf017c7fbb6903c0efda8893abd849eb40278bb22178ff0ee30f9716528f661ae1f4c507a741921b5c1da8f54c56791f5a0688267eaf47ffb5ef6bf2656c2002cef2ec09885f306c4a545ae32f75c235b, 8⟩ : CorePacked200).matrix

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
end RectangularH3.FortyEight.SmallWide.Certificate30W200
