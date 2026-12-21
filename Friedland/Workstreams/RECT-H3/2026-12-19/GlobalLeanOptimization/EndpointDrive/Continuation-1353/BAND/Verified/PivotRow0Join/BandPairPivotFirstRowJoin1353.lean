import BandPairPivotFirstRowSuffix1353
import BandPairPivotFirstRowBand1353
import BandPilotTriangularPrefix1226

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 10000

private theorem leading (j : Fin 8) :
    (pairPivotLower1200 * pairPivotUpper1200) 0 (Fin.castLE (by decide) j) =
      pairActualPivot1015 0 (Fin.castLE (by decide) j) := by
  have h := congrFun (congrFun pilot_triangular_physical_prefix1226 (0 : Fin 2)) j
  change pairActualPivot1015 0 (Fin.castLE (by decide) j) =
    (pilotLowerPrefix1226 * pilotUpperPrefix1226) 0 j at h
  rw [h, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 135)]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j <;> rfl
  · intro k _ hk
    unfold pairPivotLower1200
    rw [if_neg (Fin.not_lt_zero _), if_neg (Ne.symm hk), zero_mul]
  · simp

/-- Full original first pivot row: the old leading block and the two
disjoint new physical suffix receipts. This is not full pivot injectivity. -/
theorem band_actual_pivot_PLU_first_row1353 (j : Fin 135) :
    (pairPivotLower1200 * pairPivotUpper1200) 0 j = pairActualPivot1015 0 j := by
  by_cases h0 : j.val < 8
  · exact leading ⟨j.val,h0⟩
  · by_cases h1 : j.val < 16
    · let k : Fin 8 := ⟨j.val-8,by omega⟩
      have h := band_actual_pivot_PLU_first_row_cols8to15_1353 k
      change (pairPivotLower1200 * pairPivotUpper1200) 0 ⟨8+k.val,by omega⟩ =
        pairActualPivot1015 0 ⟨8+k.val,by omega⟩ at h
      have he : (⟨8+k.val,by omega⟩ : Fin 135) = j := Fin.ext (by change 8+(j.val-8)=j.val; omega)
      simpa only [he] using h
    · let k : Fin 119 := ⟨j.val-16,by omega⟩
      have h := band_actual_pivot_PLU_first_row_cols16to134_1353 k
      change (pairPivotLower1200 * pairPivotUpper1200) 0 ⟨16+k.val,by omega⟩ =
        pairActualPivot1015 0 ⟨16+k.val,by omega⟩ at h
      have he : (⟨16+k.val,by omega⟩ : Fin 135) = j := Fin.ext (by change 16+(j.val-16)=j.val; omega)
      simpa only [he] using h

#print axioms band_actual_pivot_PLU_first_row1353
end RectangularH3.LowDeficit.BAND
