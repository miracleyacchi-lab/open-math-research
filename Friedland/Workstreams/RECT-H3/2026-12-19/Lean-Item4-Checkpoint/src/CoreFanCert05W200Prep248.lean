import CoreFanCert05W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate05W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 9 2 7 (by decide)

private def unselectedCol (ij : Unselected149 9 6 × Fin 2) : Fin 6 :=
  (@finProdFinEquiv 3 2) (⟨ij.1.val.val-6, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 11) (Unselected149 9 6 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x9dd6476d2a902e74568d0d84ceaddfadbe1f2466550202cb0d0c4db7a38ac1ab0a7f6f9ed484a78471869834d6, 6⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 5) (Fin 11) (ZMod 1009) := (⟨0x1000000000000000000000000000001000000000000000000000000000001000000000000000000000000000001000000000000000000000000000001000000000000000, 11⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 7) (Fin 9 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000004000000000000000000000000000, 18⟩ : CorePacked200).matrix i ((@finProdFinEquiv 9 2) j)
private def DR : Matrix (Fin 11) (Fin 11) (ZMod 1009) := (⟨0x2feebaf209a6e53871db015ba80c6b3d67127029e69f1efb534702d3d44f69ded3b6cfb4f5449f76e96e1e70bd156644167e070116a18cfedd966ef5f73c286ee955a844372fe587649439c807e71151460027014f473634f724e5db7493e9c784594884fee976de96be551d19923206490bf5bca580ae8b806972a0c9b8714a187b9ee68f13bce24641cf9c9e67efeea47113795a29102, 11⟩ : CorePacked200).matrix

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
end RectangularH3.FortyEight.SmallWide.Certificate05W200
