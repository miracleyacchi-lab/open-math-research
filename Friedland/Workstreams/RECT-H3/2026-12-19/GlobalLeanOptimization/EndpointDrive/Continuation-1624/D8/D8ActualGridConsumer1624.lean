import D8CoordKernel1522
import D8CoordLabels1522
import D8ArmPhysical1552
import D8ArmH1552

namespace RectangularH3.D8Arm1552
open Gale D8Coordinate1522 Case3aD8Gale Matrix
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

/-- The exact one-sided physical containment for each mark of the fixed seed1. -/
def ArmValid1624 (m : Fin 57) : Prop :=
  ∀ z : Fin 57 → ZMod 1009,
    armsZero1422 actualX actualY (rawMark m) (fun j i => fullN.mulVec z (j,i)) →
      ∃ w, z = (sharedH m).mulVec w

def bigIndex1624 (t : I8) : Fin 57 := finSumFinEquiv t
def smallIndex1624 (t : I2) : Fin 57 := (finSumFinEquiv t).castLE (by decide)
def bigH1624 (t : I8) := sharedH (bigIndex1624 t)
def smallH1624 (t : I2) := sharedH (smallIndex1624 t)

private theorem coeff8_read1624 (i : Fin 8) (j : I8) : (L8 i j : ℂ) = coeff8 i j := by
  cases j with
  | inl j => by_cases h : j=i <;> simp [L8,coeff8,h]
  | inr j => rfl
private theorem coeff2_read1624 (i : Fin 2) (j : I2) : (L2 i j : ℂ) = coeff2 i j := by
  cases j with
  | inl j => by_cases h : j=i <;> simp [L2,coeff2,h]
  | inr j => rfl

theorem actual_test_big_of_arms1624 (hArm : ∀ m, ArmValid1624 m)
    (hBig : Function.Injective (galeReduced1422 L8 bigH1624).mulVec) :
    Function.Injective ((integralGaleTest e8 L8 actualX actualY).map
      (Int.castRingHom (ZMod 1009))).mulVec := by
  refine actual_gale_inj_of_factored1422 e8 L8 actualX actualY fullN bigH1624 pick
    free_pick1522 actual_pair_kernel1522 ?_ hBig
  intro t z ht
  have hm : rawMark (bigIndex1624 t) = e8 t := big_mark1522 t
  exact hArm (bigIndex1624 t) z (hm.symm ▸ ht)

theorem actual_test_small_of_arms1624 (hArm : ∀ m, ArmValid1624 m)
    (hSmall : Function.Injective (galeReduced1422 L2 smallH1624).mulVec) :
    Function.Injective ((integralGaleTest e2 L2 actualX actualY).map
      (Int.castRingHom (ZMod 1009))).mulVec := by
  refine actual_gale_inj_of_factored1422 e2 L2 actualX actualY fullN smallH1624 pick
    free_pick1522 actual_pair_kernel1522 ?_ hSmall
  intro t z ht
  have hm : rawMark (smallIndex1624 t) = e2 t := small_mark1522 t
  exact hArm (smallIndex1624 t) z (hm.symm ▸ ht)

theorem grid_13_38_375_coordinate1624
    (hArm : ∀ m, ArmValid1624 m)
    (hBig : Function.Injective (galeReduced1422 L8 bigH1624).mulVec)
    (hSmall : Function.Injective (galeReduced1422 L2 smallH1624).mulVec) :
    GridSpan 13 38 375 437 := by
  apply grid_13_38_375_of_two_gale_witnesses1353
  · refine ⟨e8, (fun q i => (actualX q i : ℂ)), (fun q j => (actualY q j : ℂ)), ?_⟩
    simpa only [coeff8_read1624] using
      actual_gale_of_mod_injective1353 e8 L8 actualX actualY (actual_test_big_of_arms1624 hArm hBig)
  · refine ⟨e2, (fun q i => (actualX q i : ℂ)), (fun q j => (actualY q j : ℂ)), ?_⟩
    simpa only [coeff2_read1624] using
      actual_gale_of_mod_injective1353 e2 L2 actualX actualY (actual_test_small_of_arms1624 hArm hSmall)

#print axioms grid_13_38_375_coordinate1624
end RectangularH3.D8Arm1552
