import G29RowTile1A1090B1012M8N46Read
namespace RectangularH3.External.G29.Multi1A1090B1012M8N46
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

open scoped Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem physical (i : Fin 8) (j : Fin 46) :
    (ordinaryMatrix01 1).submatrix (pivotRowPerm01 1) Fin.castSucc (ri i) (cj j) =
      ∑ t : Fin 1103, (digit (ltape i) t.val : F01)*(digit (utape j) t.val : F01) := by
  have h := zmod_matrix_tile_of_padded_rows (B:=2^31) (p:=1009) (d:=1008) (by decide)
    l u sx sy c (fun i j => (bounds i j).1) (fun i j => (bounds i j).2) exactPack i j
  rw [leadingPermuted_readback01, exactRead, ZMod.natCast_mod, Nat.cast_mul,
    Fin.sum_univ_add (a:=1098) (b:=5)]
  have htail : (∑ t : Fin 5,
      (digit (ltape i) (Fin.natAdd 1098 t).val : F01) *
      (digit (utape j) (Fin.natAdd 1098 t).val : F01)) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hp : 2^(10*1098) ≤ (2:Nat)^(10*(1098+t.val)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    have hz : digit (ltape i) (Fin.natAdd 1098 t).val = 0 := by
      change ((ltape i >>> (10*(1098+t.val))) % 1024) = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (lsmall i) hp)]
    simp only [hz, Nat.cast_zero, zero_mul]
  rw [htail, add_zero]
  exact h.symm
#print axioms physical
end
end RectangularH3.External.G29.Multi1A1090B1012M8N46
