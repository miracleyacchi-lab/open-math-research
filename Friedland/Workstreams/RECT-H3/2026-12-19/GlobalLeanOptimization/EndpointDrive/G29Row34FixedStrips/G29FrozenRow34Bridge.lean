import G29ActualFrozenTile
import G29PaddedPilotPoint

namespace RectangularH3.External.G29
noncomputable section
open scoped BigOperators Matrix
open RectangularH3.Packet.G29Packed
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option exponentiation.threshold 500

def row34L (k : Fin 35) : Nat := packedFactorDigit plupilotWholeL k.val
def row34FullL (k : Fin 1103) : Nat := packedFactorDigit plupilotWholeL k.val
def row34U {n : Nat} (t : Fin n → Nat) (k : Fin 35) (j : Fin n) : Nat :=
  packedFactorDigit (t j) k.val
def row34FullU {n : Nat} (t : Fin n → Nat) (k : Fin 1103) (j : Fin n) : Nat :=
  packedFactorDigit (t j) k.val

private theorem row34L_zero (j : Nat) (hj : 35 ≤ j) :
    packedFactorDigit plupilotWholeL j = 0 := by
  have hsmall : plupilotWholeL < 2^(10*35) := by decide +kernel
  have hpow : (2:Nat)^(10*35) ≤ 2^(10*j) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hj)
  rw [packedFactorDigit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hsmall hpow)]

theorem row34_read_strip {p q n : Nat} (hb : 46*p+q+n ≤ 1103)
    (hp : p < 24) (hq : q+n ≤ 46) (j : Fin n) :
    leadingNatEntry01 0 34 ⟨46*p+q+j.val,by omega⟩ =
      ((crossXNat01 0 35)[p]!*(crossYNat01 0 35)[q+j.val]!)%1009 := by
  unfold leadingNatEntry01
  rw [plupilot_perm]
  let u : Fin 24 := ⟨p,hp⟩
  let v : Fin 46 := ⟨q+j.val,by omega⟩
  have he : ordinaryCoords01 (u,v) = (⟨46*p+q+j.val,by omega⟩ : Fin 1103).castSucc := by
    apply Fin.ext
    change (q+j.val)+46*p = 46*p+q+j.val
    omega
  rw [← he]
  unfold ordinaryNatEntry01
  rw [Equiv.symm_apply_apply]
  unfold ordinaryNatEntryPQ01
  change ((crossXNat01 0 (fastPointPair01 0 34).1)[p]! *
    (crossYNat01 0 (fastPointPair01 0 34).2)[q+j.val]!) % 1009 = _
  rw [plupilot_pair]

theorem row34_frozen_of_prefix {n : Nat} (t : Fin n → Nat) (col : Fin n → Fin 1103)
    (h : ∀ j, ((leadingNatEntry01 0 34 (col j) : Nat) : F01) =
       ∑ k : Fin 35, (row34L k : F01)*(row34U t k j : F01)) (j : Fin n) :
    (ordinaryMatrix01 0).submatrix (pivotRowPerm01 0) Fin.castSucc 34 (col j) =
      ∑ k, (row34FullL k : F01)*(row34FullU t k j : F01) := by
  rw [leadingPermuted_readback01, h, Fin.sum_univ_add (a:=35) (b:=1068)]
  have ht : (∑ k : Fin 1068,
      (row34FullL (Fin.natAdd 35 k) : F01)*(row34FullU t (Fin.natAdd 35 k) j : F01)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    unfold row34FullL
    rw [row34L_zero _ (by change 35 ≤ 35+k.val; omega)]
    simp
  rw [ht, add_zero]
  rfl

#print axioms row34_read_strip
#print axioms row34_frozen_of_prefix
end
end RectangularH3.External.G29
