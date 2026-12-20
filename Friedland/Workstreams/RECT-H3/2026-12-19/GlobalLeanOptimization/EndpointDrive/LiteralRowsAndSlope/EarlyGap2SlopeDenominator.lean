import EarlyGap2LocalDetTransfer
import Mathlib.Tactic.NormNum.Prime
namespace RectangularH3.Gap2Legacy
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Donor roster computed by the original floor rule at (11,17,28;97). -/
def fixedGap2Roster (h : Fin 11) : ℕ :=
  (h.val + 1) * 97 / 11 - h.val * 97 / 11

theorem fixedGap2Roster_le (h : Fin 11) : fixedGap2Roster h ≤ 9 := by
  revert h
  decide +kernel

private theorem difference9_mod_ne_zero :
    ∀ i j : Fin 9, i ≠ j → (Int.castRingHom (ZMod 1009) ((j.val : ℤ) - (i.val : ℤ))) ≠ 0 := by
  decide +kernel

/-- The actual off-diagonal slope denominator of any donor is invertible
after reduction mod 1009. The diagonal uses the original zero branch. -/
def fixedGap2SlopeDenom (h : Fin 11) (i j : Fin (fixedGap2Roster h)) (hij : i ≠ j) :
    gap2Denoms := by
  refine ⟨(j.val : ℤ) - (i.val : ℤ), ?_⟩
  change IsUnit (Int.castRingHom (ZMod 1009) ((j.val : ℤ) - (i.val : ℤ)))
  let I : Fin 9 := ⟨i.val,lt_of_lt_of_le i.isLt (fixedGap2Roster_le h)⟩
  let J : Fin 9 := ⟨j.val,lt_of_lt_of_le j.isLt (fixedGap2Roster_le h)⟩
  let x : ZMod 1009 := Int.castRingHom (ZMod 1009) ((j.val : ℤ) - (i.val : ℤ))
  have hn : x ≠ 0 := by
    exact difference9_mod_ne_zero I J (fun he => hij (Fin.ext (congrArg (fun z : Fin 9 => z.val) he)))
  have hv : x.val ≠ 0 := fun hv => hn ((ZMod.val_eq_zero x).mp hv)
  have hc : Nat.Coprime x.val 1009 := Nat.Coprime.symm <|
    (Nat.Prime.coprime_iff_not_dvd (show Nat.Prime 1009 by norm_num)).mpr
      (fun hd => hv (Nat.eq_zero_of_dvd_of_lt hd x.val_lt))
  change IsUnit x
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime _ _).mpr hc

#print axioms fixedGap2SlopeDenom
end
end RectangularH3.Gap2Legacy
