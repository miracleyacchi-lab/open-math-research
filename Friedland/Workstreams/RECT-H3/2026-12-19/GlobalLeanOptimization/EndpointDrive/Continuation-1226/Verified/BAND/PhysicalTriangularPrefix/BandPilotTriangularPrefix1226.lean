import BandPairANBlockFormula1139
import BandPairPilotRow1
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators

def pilotLowerPrefix1226 : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![1, 0; 1, 1]

def pilotUpperPrefix1226 : Matrix (Fin 2) (Fin 8) (ZMod 1009) :=
  !![1, 163, 942, 740, 511, 84, 1000, 270; 0, 242, 489, 763, 728, 531, 361, 744]

private def pcols (k : Fin 8) : Fin 135 := ⟨k.val, by omega⟩
private def prows (k : Fin 2) : Fin 135 := ⟨k.val, by omega⟩

/-- The triangular product on the same physical 2×8 band; not a full 135-pivot receipt. -/
theorem pilot_triangular_physical_prefix1226 :
    pairActualPivot1015.submatrix prows pcols =
      pilotLowerPrefix1226 * pilotUpperPrefix1226 := by
  have hp0 (k : Fin 135) : pairActualPivot1015 (prows 0) k =
      (pairPilotRow0.getD k.val 0 : ZMod 1009) :=
    pair_actual_pivot_word_1104 0 pairPilotRow0 literal_pair_pilot_row0 k
  have hp1 (k : Fin 135) : pairActualPivot1015 (prows 1) k =
      (pairPilotRow1.getD k.val 0 : ZMod 1009) :=
    pair_actual_pivot_word_1104 1 pairPilotRow1 literal_pair_pilot_row1 k
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Fin.sum_univ_two]
  fin_cases i
  · change pairActualPivot1015 (prows 0) (pcols j) = _
    rw [hp0]
    fin_cases j <;> decide +kernel
  · change pairActualPivot1015 (prows 1) (pcols j) = _
    rw [hp1]
    fin_cases j <;> decide +kernel

#print axioms pilot_triangular_physical_prefix1226
end RectangularH3.LowDeficit.BAND
