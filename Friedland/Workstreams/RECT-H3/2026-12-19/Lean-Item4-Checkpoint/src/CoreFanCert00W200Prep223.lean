import CoreFanCert00W200Raw
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate00W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e : (Fin 9 × Fin 1) ≃ Fin 6 ⊕ Fin 3 :=
  (@finProdFinEquiv 9 1).trans (@finSumFinEquiv 6 3).symm
private def k : (Unselected149 9 6 × Fin 1) ≃ Fin 3 where
  toFun := fun ij => ⟨ij.1.val.val-6, by have h := ij.1.val.isLt; omega⟩
  invFun := fun z => (⟨⟨z.val+6, by have h := z.isLt; omega⟩, by change 6 ≤ z.val+6; omega⟩, 0)
  left_inv := by
    intro ⟨i,j⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Fin.ext
      have h := i.property
      change i.val.val - 6 + 6 = i.val.val
      omega
    · exact Subsingleton.elim _ _
  right_inv := by intro i; apply Fin.ext; simp

private def UR : Matrix (Fin 6) (Unselected149 9 6 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x3702b8915f6a966fb86154d, 3⟩ : CorePacked200).matrix i (k j)
private def JL : Matrix (Fin 3) (Fin 6) (ZMod 1009) :=
  (⟨0x4000000000000000010000000000000000040000000, 6⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 3) (Fin 9 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x100000000000000000000000010000000000000000000000001000000000000000, 9⟩ : CorePacked200).matrix i ((@finProdFinEquiv 9 1) j)
private def DR : Matrix (Fin 6) (Fin 6) (ZMod 1009) :=
  (⟨0xf773de6c95c8aa9a51bbe9e6e62ed4d6e3a548b4d0885822cde1c06c2c21360499c1e87d789d1c05573cf6561e, 6⟩ : CorePacked200).matrix

abbrev U := unselectedCore157 (k := 6) x y
abbrev D := target.map (Int.castRingHom (ZMod 1009))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem pilotPreconditions :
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

#print axioms pilotPreconditions
end RectangularH3.FortyEight.SmallWide.Certificate00W200
