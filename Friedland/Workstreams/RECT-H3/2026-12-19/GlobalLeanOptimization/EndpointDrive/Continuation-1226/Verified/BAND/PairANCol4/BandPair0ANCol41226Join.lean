import BandPair0ANCol41226Part0
import BandPair0ANCol41226Part1
import BandPair0ANCol41226Part2
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
theorem band_pair0_AN_col4_1226 : (pilotPairMatrix * pairPilotN) 0 (4:Fin 34) = 0 := by
  let res : Fin 9 → Nat := ![613,4,681,641,108,143,205,1004,374]
  have hr (b : Fin 9) : pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) b.val = res b := by
    fin_cases b
    · exact band_pair0_block0_col4_1226
    · exact band_pair0_block1_col4_1226
    · exact band_pair0_block2_col4_1226
    · exact band_pair0_block3_col4_1226
    · exact band_pair0_block4_col4_1226
    · exact band_pair0_block5_col4_1226
    · exact band_pair0_block6_col4_1226
    · exact band_pair0_block7_col4_1226
    · exact band_pair0_block8_col4_1226
  have hs : (∑ b : Fin 9, pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) b.val) = ∑ b : Fin 9, res b :=
    Finset.sum_congr rfl (fun b _ => hr b)
  let tail : ZMod 1009 := (pairPilotRow0.getD (135+(4:Fin 34).val) 0 : Nat)
  have hnum : ((∑ b : Fin 9, res b : Nat) : ZMod 1009) + tail = 0 := by
    decide +kernel
  exact (pair_actual_AN_of_blocks1139 0 (4:Fin 34) pairPilotRow0 literal_pair_pilot_row0).trans
    ((congrArg (fun z : Nat => (z : ZMod 1009) + tail) hs).trans hnum)
#print axioms band_pair0_AN_col4_1226
end RectangularH3.LowDeficit.BAND
