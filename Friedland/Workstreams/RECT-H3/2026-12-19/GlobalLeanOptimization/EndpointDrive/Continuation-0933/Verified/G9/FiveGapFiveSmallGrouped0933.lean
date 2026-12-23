import EarlyGroupedGate0411
namespace RectangularH3.Backwards107
/-- Five bounded packet ledgers, not five finite tangent-matrix searches.
Every complete grouped Gate is consumed. -/
theorem five_gap_five_small_even_grouped0933 {m : ℕ} (hm : 3≤m) (hn : m≤7) :
    activeGroupedHit0411 5 (2*m) (2*m+5) := by
  have h : m=3∨m=4∨m=5∨m=6∨m=7 := by omega
  rcases h with h|h|h|h|h
  · subst m
    unfold activeGroupedHit0411 ActiveGroupedGate0411
    rw [show expected 5 (2*3) (2*3+5)=17 by decide +kernel]
    refine ⟨![3,3,3,4,4],3,![0,0,1,2,1],![![0,0,0,0,3],![3,0,0,0,0],![3,0,0,0,0],![0,4,0,0,0],![0,0,4,0,0]],?_⟩
    unfold GroupedBudget0411
    decide +kernel
  · subst m
    unfold activeGroupedHit0411 ActiveGroupedGate0411
    rw [show expected 5 (2*4) (2*4+5)=22 by decide +kernel]
    refine ⟨![4,4,4,4,6],3,![0,0,0,2,2],![![0,0,4,0,0],![4,0,0,0,0],![4,0,0,0,0],![0,0,4,0,0],![0,3,0,3,0]],?_⟩
    unfold GroupedBudget0411
    decide +kernel
  · subst m
    unfold activeGroupedHit0411 ActiveGroupedGate0411
    rw [show expected 5 (2*5) (2*5+5)=27 by decide +kernel]
    refine ⟨![5,5,5,6,6],3,![0,0,1,2,1],![![0,0,0,0,5],![4,0,0,1,0],![5,0,0,0,0],![0,3,3,0,0],![0,4,2,0,0]],?_⟩
    unfold GroupedBudget0411
    decide +kernel
  · subst m
    unfold activeGroupedHit0411 ActiveGroupedGate0411
    rw [show expected 5 (2*6) (2*6+5)=32 by decide +kernel]
    refine ⟨![6,6,7,6,7],3,![0,1,1,1,1],![![0,0,6,0,0],![0,0,0,6,0],![0,5,0,0,2],![6,0,0,0,0],![0,5,2,0,0]],?_⟩
    unfold GroupedBudget0411
    decide +kernel
  · subst m
    unfold activeGroupedHit0411 ActiveGroupedGate0411
    rw [show expected 5 (2*7) (2*7+5)=37 by decide +kernel]
    refine ⟨![7,7,8,6,9],3,![0,1,0,1,2],![![0,0,7,0,0],![0,0,0,7,0],![8,0,0,0,0],![0,4,2,0,0],![0,4,0,5,0]],?_⟩
    unfold GroupedBudget0411
    decide +kernel
#print axioms five_gap_five_small_even_grouped0933
end RectangularH3.Backwards107
