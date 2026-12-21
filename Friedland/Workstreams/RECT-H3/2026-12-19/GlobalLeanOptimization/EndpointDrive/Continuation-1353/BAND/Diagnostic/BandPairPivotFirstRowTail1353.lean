import BandPilotTriangularFactors1200
import BandPairPivotWordReadback1104
import BandPairPilotRow0

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 9000

private def col (j : Fin 127) : Fin 135 := ⟨8+j.val,by omega⟩
private abbrev U0 : Array Nat := pairPivotUpperTape1200.getD 0 #[]

/-- Compare the two tail tapes once, without running any row computation in
the source matrix and without repeating the accepted leading 2×8 block. -/
private theorem first_row_tail_tape :
    U0.extract 8 135 = pairPilotRow0.extract 8 135 := by rfl

private theorem first_row_tail_entries (j : Fin 127) :
    U0.getD (8+j.val) 0 = pairPilotRow0.getD (8+j.val) 0 := by
  have hu : j.val < (U0.extract 8 135).size := by change j.val < 127; exact j.isLt
  have ha : j.val < (pairPilotRow0.extract 8 135).size := by change j.val < 127; exact j.isLt
  have hu' : 8+j.val < U0.size := by change 8+j.val < 135; omega
  have ha' : 8+j.val < pairPilotRow0.size := by change 8+j.val < 169; omega
  calc
    U0.getD (8+j.val) 0 = U0[8+j.val]'hu' := (Array.getElem_eq_getD (h:=hu') 0).symm
    _ = (U0.extract 8 135)[j.val]'hu := (Array.getElem_extract hu).symm
    _ = (pairPilotRow0.extract 8 135)[j.val]'ha := by
      exact congrArg (fun xs => xs.getD j.val 0) first_row_tail_tape |>
        (fun h => (Array.getElem_eq_getD (h:=hu) 0).trans (h.trans (Array.getElem_eq_getD (h:=ha) 0).symm))
    _ = pairPilotRow0[8+j.val]'ha' := Array.getElem_extract ha
    _ = pairPilotRow0.getD (8+j.val) 0 := Array.getElem_eq_getD (h:=ha') 0

theorem band_actual_pivot_PLU_first_row_tail1353 (j : Fin 127) :
    (pairPivotLower1200 * pairPivotUpper1200) 0 (col j) =
      pairActualPivot1015 0 (col j) := by
  rw [pair_actual_pivot_word_1104 0 pairPilotRow0 literal_pair_pilot_row0, Matrix.mul_apply]
  rw [Finset.sum_eq_single (0 : Fin 135)]
  · have hne : (0 : Fin 135) ≠ col j := by intro h; have := congrArg Fin.val h; change 0=8+j.val at this; omega
    rw [show pairPivotLower1200 0 0 = 1 from rfl, one_mul]
    unfold pairPivotUpper1200
    rw [if_neg (Fin.not_lt_zero _), if_neg hne]
    exact congrArg (fun n : Nat => (n : ZMod 1009)) (first_row_tail_entries j)
  · intro k _ hk
    unfold pairPivotLower1200
    rw [if_neg (Fin.not_lt_zero _), if_neg (Ne.symm hk), zero_mul]
  · simp

#print axioms band_actual_pivot_PLU_first_row_tail1353
end RectangularH3.LowDeficit.BAND
