import BandPairANBlockFormula1139
import BandPairPilotRow1
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators

def pilotLeftPrefix1226 : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![748, 262; 763, 246]

def pilotLeftPrefixOutput1226 : Matrix (Fin 2) (Fin 8) (ZMod 1009) :=
  !![1, 0, 917, 864, 546, 973, 736, 461; 0, 1, 223, 24, 495, 465, 14, 395]

private def pcols (k : Fin 8) : Fin 135 := ⟨k.val, by omega⟩
private def prows (k : Fin 2) : Fin 135 := ⟨k.val, by omega⟩

/-- Exact 2×8 physical band after two-row leading pivot normalization.
This shows the leading identity minor only, not the full 135-pivot receipt. -/
theorem pilot_left_physical_prefix1226 :
    pilotLeftPrefix1226 * pairActualPivot1015.submatrix prows pcols =
      pilotLeftPrefixOutput1226 := by
  have hp0 (k : Fin 135) : pairActualPivot1015 (prows 0) k =
      (pairPilotRow0.getD k.val 0 : ZMod 1009) :=
    pair_actual_pivot_word_1104 0 pairPilotRow0 literal_pair_pilot_row0 k
  have hp1 (k : Fin 135) : pairActualPivot1015 (prows 1) k =
      (pairPilotRow1.getD k.val 0 : ZMod 1009) :=
    pair_actual_pivot_word_1104 1 pairPilotRow1 literal_pair_pilot_row1 k
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Fin.sum_univ_two, hp0, hp1]
  fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms pilot_left_physical_prefix1226
end RectangularH3.LowDeficit.BAND
