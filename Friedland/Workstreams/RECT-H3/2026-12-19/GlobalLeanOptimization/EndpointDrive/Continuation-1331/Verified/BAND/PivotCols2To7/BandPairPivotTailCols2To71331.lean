import BandPilotTriangularFactors1200
import BandPairPivotWordReadback1104
import BandPairPilotRow134

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private def cols (j : Fin 6) : Fin 135 := ⟨2+j.val,by omega⟩
private def emb : Fin 8 ↪ Fin 135 where
  toFun k := Fin.castLE (by decide) k
  inj' _ _ h := Fin.ext (congrArg (@Fin.val 135) h)

theorem band_actual_pivot_PLU_tail_cols2to7_1331 (j : Fin 6) :
    (pairPivotLower1200 * pairPivotUpper1200) 134 (cols j) =
      pairActualPivot1015 134 (cols j) := by
  let S : Finset (Fin 135) := (Finset.univ : Finset (Fin 8)).map emb
  have hu (k : Fin 135) (hk : k ∉ S) :
      pairPivotUpper1200 k (cols j) = 0 := by
    apply pair_pivot_upper_triangular1200
    change 2+j.val < k.val
    by_contra h
    have hlt : k.val < 8 := by omega
    exact hk (Finset.mem_map.mpr ⟨⟨k.val,hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [pair_actual_pivot_word_1104 134 pairPilotRow134 literal_pair_pilot_row134, Matrix.mul_apply]
  have hs : (∑ k ∈ S, pairPivotLower1200 134 k * pairPivotUpper1200 k (cols j)) =
      ∑ k : Fin 135, pairPivotLower1200 134 k * pairPivotUpper1200 k (cols j) := by
    apply Finset.sum_subset (by simp)
    intro k _ hk
    rw [hu k hk, mul_zero]
  rw [← hs]
  change (∑ k ∈ (Finset.univ : Finset (Fin 8)).map emb,
    pairPivotLower1200 134 k * pairPivotUpper1200 k (cols j)) = _
  rw [Finset.sum_map]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  fin_cases j <;> rfl

#print axioms band_actual_pivot_PLU_tail_cols2to7_1331
end RectangularH3.LowDeficit.BAND
