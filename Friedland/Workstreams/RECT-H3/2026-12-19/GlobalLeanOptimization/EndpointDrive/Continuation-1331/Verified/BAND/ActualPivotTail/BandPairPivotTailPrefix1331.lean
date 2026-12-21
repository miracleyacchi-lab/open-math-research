import BandPilotTriangularFactors1200
import BandPairPivotWordReadback1104
import BandPairPilotRow134

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private def jcol (j : Fin 2) : Fin 135 := Fin.castLE (by decide) j

/-- First two columns of the actual final pivot row. Only two summands
of the fixed triangular factors are needed, not all 135 products. -/
theorem band_actual_pivot_PLU_tail_prefix1331 (j : Fin 2) :
    (pairPivotLower1200 * pairPivotUpper1200) 134 (jcol j) =
      pairActualPivot1015 134 (jcol j) := by
  have hu (k : Fin 135) (hk : k ∉ ({0,1} : Finset (Fin 135))) :
      pairPivotUpper1200 k (jcol j) = 0 := by
    apply pair_pivot_upper_triangular1200
    change (jcol j).val < k.val
    have hk0 : k.val ≠ 0 := fun h => hk (by have hh : k = 0 := Fin.ext h; simp [hh])
    have hk1 : k.val ≠ 1 := fun h => hk (by have hh : k = 1 := Fin.ext h; simp [hh])
    change j.val < k.val
    omega
  rw [pair_actual_pivot_word_1104 134 pairPilotRow134 literal_pair_pilot_row134, Matrix.mul_apply]
  have hs : (∑ k ∈ ({0,1} : Finset (Fin 135)),
      pairPivotLower1200 134 k * pairPivotUpper1200 k (jcol j)) =
      ∑ k : Fin 135, pairPivotLower1200 134 k * pairPivotUpper1200 k (jcol j) := by
    apply Finset.sum_subset (by simp)
    intro k _ hk
    rw [hu k hk, mul_zero]
  rw [← hs, Finset.sum_pair (by decide : (0 : Fin 135) ≠ 1)]
  fin_cases j <;> rfl

#print axioms band_actual_pivot_PLU_tail_prefix1331
end RectangularH3.LowDeficit.BAND
