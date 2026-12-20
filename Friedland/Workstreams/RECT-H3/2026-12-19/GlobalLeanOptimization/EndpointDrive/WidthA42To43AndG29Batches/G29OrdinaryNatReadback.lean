import G29OrdinaryNatFactors
import G29OrdinaryFastPoints
import G29Block01OrdinaryBilinear
namespace RectangularH3.External.G29
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem rawX_pmResidue (x : Fin 608) (j : Fin 25) :
    (rawX01Int x j : F01) = (pmResidue01 x.val j.val : Nat) := by
  rw [rawX01Int_eq, Int.cast_natCast, pmAt_eq_jump]
  rfl

private theorem rawY_pmResidue (x : Fin 608) (j : Fin 47) :
    (rawY01Int x j : F01) = (pmResidue01 x.val (25+j.val) : Nat) := by
  rw [rawY01Int_eq, Int.cast_natCast, pmAt_eq_jump]
  rfl

private theorem xInv01 (k : Fin 2) :
    (xmod01 k 0)⁻¹ = ((if k.val=0 then 94 else 680 : Nat) : F01) := by
  rw [xmod01, rawX_pmResidue]
  fin_cases k <;> decide +kernel

private theorem yInv01 (k : Fin 2) :
    (ymod01 k 0)⁻¹ = ((if k.val=0 then 337 else 838 : Nat) : F01) := by
  rw [ymod01, rawY_pmResidue]
  fin_cases k <;> decide +kernel

private theorem normalizedNat01_cast (k x s j inv : Nat) :
    (normalizedNat01 k x s j inv : F01) =
      (pmResidue01 x j : F01) -
        (pmResidue01 k j : F01) * (inv : F01) * (pmResidue01 x s : F01) := by
  unfold normalizedNat01
  rw [ZMod.natCast_mod, Nat.cast_sub]
  · simp only [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_mul]
  · have h := Nat.mod_lt (pmResidue01 k j * inv * pmResidue01 x s) (by decide : 0<1009)
    omega

theorem ordinaryXResidue_fast (k : Fin 2) (i : Fin 1103) (j : Fin 24) :
    ordinaryXResidue01 k i j =
      (((crossXNat01 k.val (fastPointPair01 k.val i.val).1)[j.val]!) : Nat) := by
  rw [crossXNat01_get, normalizedNat01_cast, fastPointPair01_eq]
  unfold ordinaryXResidue01
  dsimp only
  rw [div_eq_mul_inv, xInv01, xmod01, rawX_pmResidue, rawX_pmResidue, rawX_pmResidue]
  rfl

theorem ordinaryYResidue_fast (k : Fin 2) (i : Fin 1103) (j : Fin 46) :
    ordinaryYResidue01 k i j =
      (((crossYNat01 k.val (fastPointPair01 k.val i.val).2)[j.val]!) : Nat) := by
  rw [crossYNat01_get, normalizedNat01_cast, fastPointPair01_eq]
  unfold ordinaryYResidue01
  dsimp only
  rw [div_eq_mul_inv, yInv01, ymod01, rawY_pmResidue, rawY_pmResidue, rawY_pmResidue]
  rfl

theorem ordinaryDot_fast_of_zero (k : Fin 2) (i : Fin 1103)
    (h : ordinaryDotNatFast01 k.val (fastPointPair01 k.val i.val).1
      (fastPointPair01 k.val i.val).2 = 0) :
    transposeRestricted01 reducedMod01 k (ordinaryPick01 k i) (literalSharedQVec01 k) = 0 :=
  ordinaryDot01_of_factorLists k i _ _ (crossXNat01_length _ _) (crossYNat01_length _ _)
    (ordinaryXResidue_fast k i) (ordinaryYResidue_fast k i) h

#print axioms ordinaryXResidue_fast
#print axioms ordinaryYResidue_fast
#print axioms ordinaryDot_fast_of_zero
end
end RectangularH3.External.G29
