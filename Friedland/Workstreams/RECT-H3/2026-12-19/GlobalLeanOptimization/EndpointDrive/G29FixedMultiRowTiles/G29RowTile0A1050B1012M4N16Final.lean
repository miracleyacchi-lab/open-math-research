import G29RowTile0A1050B1012M4N16Read
namespace RectangularH3.External.G29.Multi0A1050B1012M4N16
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

open scoped Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem physical (i : Fin 4) (j : Fin 16) :
    (ordinaryMatrix01 0).submatrix (pivotRowPerm01 0) Fin.castSucc (ri i) (cj j) =
      ∑ t : Fin 1103, (digit (ltape i) t.val : F01)*(digit (utape j) t.val : F01) := by
  have h := zmod_matrix_tile_of_padded_rows (B:=2^31) (p:=1009) (d:=1008) (by decide)
    l u sx sy c (fun i j => (bounds i j).1) (fun i j => (bounds i j).2) exactPack i j
  rw [leadingPermuted_readback01, exactRead, ZMod.natCast_mod, Nat.cast_mul,
    Fin.sum_univ_add (a:=1054) (b:=49)]
  have htail : (∑ t : Fin 49,
      (digit (ltape i) (Fin.natAdd 1054 t).val : F01) *
      (digit (utape j) (Fin.natAdd 1054 t).val : F01)) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hp : 2^(10*1054) ≤ (2:Nat)^(10*(1054+t.val)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    have hz : digit (ltape i) (Fin.natAdd 1054 t).val = 0 := by
      change ((ltape i >>> (10*(1054+t.val))) % 1024) = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (lsmall i) hp)]
    simp only [hz, Nat.cast_zero, zero_mul]
  rw [htail, add_zero]
  exact h.symm
#print axioms physical
end
end RectangularH3.External.G29.Multi0A1050B1012M4N16
