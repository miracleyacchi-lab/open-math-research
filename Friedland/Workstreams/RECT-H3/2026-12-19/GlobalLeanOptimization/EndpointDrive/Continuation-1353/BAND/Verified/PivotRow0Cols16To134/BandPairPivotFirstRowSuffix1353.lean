import BandPilotTriangularFactors1200
import BandPairPivotWordReadback1104
import BandPairPilotRow0

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 9000

private def col (j : Fin 119) : Fin 135 := ⟨16+j.val,by omega⟩
private abbrev U0 : Array Nat := pairPivotUpperTape1200.getD 0 #[]

/-- List projections avoid the allocation of rebuilding a wide array in
the previous Array.extract trial. -/
private theorem first_row_suffix :
    U0.toList.drop 16 = (pairPilotRow0.toList.take 135).drop 16 := by rfl

private theorem first_row_suffix_entries (j : Fin 119) :
    U0.getD (16+j.val) 0 = pairPilotRow0.getD (16+j.val) 0 := by
  have hU : U0.size = 135 := rfl
  have hA : pairPilotRow0.size = 169 := rfl
  have hu : j.val < (U0.toList.drop 16).length := by
    simpa only [List.length_drop,Array.length_toList,hU] using j.isLt
  have ha : j.val < ((pairPilotRow0.toList.take 135).drop 16).length := by
    change j.val < 119; exact j.isLt
  have hu' : 16+j.val < U0.size := by rw [hU]; omega
  have ha' : 16+j.val < pairPilotRow0.size := by rw [hA]; omega
  calc
    U0.getD (16+j.val) 0 = U0[16+j.val]'hu' := (Array.getElem_eq_getD (h:=hu') 0).symm
    _ = (U0.toList.drop 16)[j.val]'hu := by
      simp only [List.getElem_drop, Array.getElem_toList]
    _ = ((pairPilotRow0.toList.take 135).drop 16)[j.val]'ha := by
      have h := congrArg (fun l => l[j.val]?.getD 0) first_row_suffix
      simpa only [getElem?_pos (U0.toList.drop 16) j.val hu,
        getElem?_pos ((pairPilotRow0.toList.take 135).drop 16) j.val ha,Option.getD_some] using h
    _ = pairPilotRow0[16+j.val]'ha' := by simp only [List.getElem_drop,List.getElem_take,Array.getElem_toList]
    _ = pairPilotRow0.getD (16+j.val) 0 := Array.getElem_eq_getD (h:=ha') 0

theorem band_actual_pivot_PLU_first_row_cols16to134_1353 (j : Fin 119) :
    (pairPivotLower1200 * pairPivotUpper1200) 0 (col j) =
      pairActualPivot1015 0 (col j) := by
  rw [pair_actual_pivot_word_1104 0 pairPilotRow0 literal_pair_pilot_row0, Matrix.mul_apply]
  rw [Finset.sum_eq_single (0 : Fin 135)]
  · have hne : (0 : Fin 135) ≠ col j := by intro h; have := congrArg Fin.val h; change 0=16+j.val at this; omega
    rw [show pairPivotLower1200 0 0 = 1 from rfl, one_mul]
    unfold pairPivotUpper1200
    rw [if_neg (Fin.not_lt_zero _), if_neg hne]
    exact congrArg (fun n : Nat => (n : ZMod 1009)) (first_row_suffix_entries j)
  · intro k _ hk
    unfold pairPivotLower1200
    rw [if_neg (Fin.not_lt_zero _), if_neg (Ne.symm hk), zero_mul]
  · simp

#print axioms band_actual_pivot_PLU_first_row_cols16to134_1353
end RectangularH3.LowDeficit.BAND
