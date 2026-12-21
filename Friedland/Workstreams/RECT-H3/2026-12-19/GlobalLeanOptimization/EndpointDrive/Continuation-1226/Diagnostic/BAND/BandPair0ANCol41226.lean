import BandPairANBlockFormula1139
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
theorem band_pair0_block0_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 0 = 613 := by
  decide +kernel
#print axioms band_pair0_block0_col4_1226
theorem band_pair0_block1_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 1 = 4 := by
  decide +kernel
#print axioms band_pair0_block1_col4_1226
theorem band_pair0_block2_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 2 = 681 := by
  decide +kernel
#print axioms band_pair0_block2_col4_1226
theorem band_pair0_block3_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 3 = 641 := by
  decide +kernel
#print axioms band_pair0_block3_col4_1226
theorem band_pair0_block4_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 4 = 108 := by
  decide +kernel
#print axioms band_pair0_block4_col4_1226
theorem band_pair0_block5_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 5 = 143 := by
  decide +kernel
#print axioms band_pair0_block5_col4_1226
theorem band_pair0_block6_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 6 = 205 := by
  decide +kernel
#print axioms band_pair0_block6_col4_1226
theorem band_pair0_block7_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 7 = 1004 := by
  decide +kernel
#print axioms band_pair0_block7_col4_1226
theorem band_pair0_block8_col4_1226 :
    pairANBlockResidue1139 pairPilotRow0 (4:Fin 34) 8 = 374 := by
  decide +kernel
#print axioms band_pair0_block8_col4_1226
theorem band_pair0_AN_col4_1226 : (pilotPairMatrix * pairPilotN) 0 (4:Fin 34) = 0 := by
  rw [pair_actual_AN_of_blocks1139 0 (4:Fin 34) pairPilotRow0 literal_pair_pilot_row0]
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
  rw [Finset.sum_congr rfl (fun b _ => hr b)] <;>
    (simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl)
#print axioms band_pair0_AN_col4_1226
end RectangularH3.LowDeficit.BAND
