import G29PaddedPilotPoint
import G29PaddedPilotNumbers
import G29LeadingPermutedReadback
import Mathlib.Tactic.FinCases
namespace RectangularH3.External.G29
noncomputable section
open RectangularH3.Packet.G29Packed
open scoped BigOperators Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem plupilot_read :
    ∀ i j, leadingNatEntry01 0 (plupilotI i) (plupilotJ j) =
      plupilotX i*plupilotY j%1009 := by
  intro i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change ordinaryNatEntry01 0 (pivotRowPerm01 0 34) (plupilotJ j).castSucc = _
  rw [plupilot_perm]
  unfold ordinaryNatEntry01 ordinaryNatEntryPQ01
  change (((crossXNat01 0 (fastPointPair01 0 34).1)[(ordinaryCoords01.symm (plupilotJ j).castSucc).1.val]!) *
    ((crossYNat01 0 (fastPointPair01 0 34).2)[(ordinaryCoords01.symm (plupilotJ j).castSucc).2.val]!)) % 1009 = _
  rw [plupilot_pair]
  fin_cases j <;> decide +kernel

theorem literal_plu_pilot (i : Fin 1) (j : Fin 4) :
    (ordinaryMatrix01 0).submatrix (pivotRowPerm01 0) Fin.castSucc
      (plupilotI i) (plupilotJ j) =
    ∑ k, (plupilotL i k : F01)*(plupilotU k j : F01) := by
  have h := zmod_matrix_tile_of_padded_pack (B:=2^31) (p:=1009) (d:=1008) (by decide)
    plupilotL plupilotU plupilotX plupilotY plupilotC
    (fun i j => (plupilot_arithmetic i j).1)
    (fun i j => (plupilot_arithmetic i j).2) plupilot_pack i j
  rw [leadingPermuted_readback01, plupilot_read, ZMod.natCast_mod, Nat.cast_mul]
  exact h.symm
#print axioms literal_plu_pilot
end
end RectangularH3.External.G29
