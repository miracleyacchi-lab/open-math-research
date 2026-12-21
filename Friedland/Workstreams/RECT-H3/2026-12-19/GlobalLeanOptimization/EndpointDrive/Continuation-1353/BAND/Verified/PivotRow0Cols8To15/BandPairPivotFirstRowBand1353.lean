import BandPilotTriangularFactors1200
import BandPairPivotWordReadback1104
import BandPairPilotRow0

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 9000

private def col (j : Fin 8) : Fin 135 := ⟨8+j.val,by omega⟩
theorem band_actual_pivot_PLU_first_row_cols8to15_1353 (j : Fin 8) :
    (pairPivotLower1200 * pairPivotUpper1200) 0 (col j) =
      pairActualPivot1015 0 (col j) := by
  rw [pair_actual_pivot_word_1104 0 pairPilotRow0 literal_pair_pilot_row0, Matrix.mul_apply]
  rw [Finset.sum_eq_single (0 : Fin 135)]
  · have hne : (0 : Fin 135) ≠ col j := by intro h; have := congrArg Fin.val h; change 0=8+j.val at this; omega
    rw [show pairPivotLower1200 0 0 = 1 from rfl, one_mul]
    unfold pairPivotUpper1200
    rw [if_neg (Fin.not_lt_zero _), if_neg hne]
    fin_cases j <;> rfl
  · intro k _ hk
    unfold pairPivotLower1200
    rw [if_neg (Fin.not_lt_zero _), if_neg (Ne.symm hk), zero_mul]
  · simp

#print axioms band_actual_pivot_PLU_first_row_cols8to15_1353
end RectangularH3.LowDeficit.BAND
