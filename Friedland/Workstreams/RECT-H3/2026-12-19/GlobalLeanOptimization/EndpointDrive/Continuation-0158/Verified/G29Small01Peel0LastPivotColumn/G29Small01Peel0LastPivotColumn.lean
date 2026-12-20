import G29Small01Peel0AllPivotRows
namespace RectangularH3.External.G29.Small01.Bank0
open Matrix RectangularH3.SparsePeeling
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private theorem orient_before61 :
    ∀ j : Fin 1103, j.val < 61 → orient j = true := by decide +kernel

/-- Only column 61, the unique column-oriented pivot, can constrain a tail row. -/
theorem all_actual_pivot_checks_of_lastColumn
    (hz : ∀ i : Fin 1103, 62 ≤ i.val → bankOrdered i 61 = 0) :
    ∀ i : Fin 1103, checkPivot i = true := by
  intro i
  by_cases hi : i.val < pivotCount
  · exact all_actual_pivot_rows i hi
  unfold checkPivot
  rw [if_neg hi, Bool.true_and]
  apply List.all_eq_true.mpr
  intro c _
  unfold checkCandidate
  apply decide_eq_true
  by_cases hj : (index invC c).val = 61
  · left
    have he : index invC c = (61 : Fin 1103) := Fin.ext hj
    obtain ⟨j, rfl⟩ := cOrder.surjective c
    change index invC (index cTape j) = (61 : Fin 1103) at he
    rw [cinv] at he
    subst j
    exact hz i (by simpa [pivotCount] using Nat.le_of_not_lt hi)
  · right
    refine ⟨fun h _ => (hi h).elim, fun h _ => orient_before61 _ ?_⟩
    change (index invC c).val < 62 at h
    omega
#print axioms all_actual_pivot_checks_of_lastColumn
end
end RectangularH3.External.G29.Small01.Bank0
