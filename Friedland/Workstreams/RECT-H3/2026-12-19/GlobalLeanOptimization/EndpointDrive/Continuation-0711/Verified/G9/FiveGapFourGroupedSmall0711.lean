import EarlyGroupedGate0411
import FiveAllWidthSmallFixed0711
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- The smallest even gap-four endpoint is already an actual grouped
route, so generating a new finite matrix certificate would be redundant. -/
theorem five_6_10_grouped0711 : activeGroupedHit0411 5 6 10 := by
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [show expected 5 6 10=16 by decide +kernel]
  refine ⟨(![3,3,3,3,4] : Fin 5 → ℕ),2,(![0,0,0,1,1] : Fin 5→Fin 2),
    (![![0,0,0,0,3],![0,0,0,0,3],![0,3,0,0,0],![0,0,3,0,0],![0,2,0,2,0]] : Fin 5→Fin 5→ℕ),?_⟩
  unfold GroupedBudget0411
  decide +kernel

#print axioms five_6_10_grouped0711
end RectangularH3.Backwards107
