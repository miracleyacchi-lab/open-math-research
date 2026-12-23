import EarlyActiveGate0338
import Plateau
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

/-- The previously checked X2 example is in an earlier arithmetic gate.
No new geometric computation. -/
theorem x2_example_old_active0853 : activePermutationHit0338 13 23 53 := by
  unfold activePermutationHit0338
  rw [show expected 13 23 53 = 183 by decide +kernel]
  refine ⟨(![14,14,14,14,14,14,14,14,14,14,14,14,15] : Fin 13→ℕ),
    ⟨![2,3,4,5,6,7,8,9,10,11,12,0,1],![11,12,0,1,2,3,4,5,6,7,8,9,10],by decide,by decide⟩,?_⟩
  decide +kernel

#print axioms x2_example_old_active0853
end RectangularH3.Backwards107
