import LowerOddBoundaryCutP250225
import ReducedLeafInputs0013

namespace RectangularH3.Backwards107

def p26EarlyGuard0225 (a b c : Nat) : Prop :=
  scopeAfterLowerOddBoundary0225 a b c ∧
  Cap scopeAfterLowerOddBoundary0225 a b c

/-- Exact remaining obligations on the real P26 lower-odd root, with overlapping early
and smallDeficit handled first. This is an equivalence, not a proof of the
geometric inputs. -/
theorem official_p26_early_reduced0225 : H3Exact ↔ ReducedLeafInputs0013 p26EarlyGuard0225 := by
  constructor
  · intro h
    have hE := official_after_lower_odd_boundary0225.mp h
    constructor <;> intro a b c hs hq <;> intros <;>
      exact hE a b c hs hq.1 hq.2
  · intro p
    apply official_after_lower_odd_boundary0225.mpr
    intro a b c hs hp hc
    exact grid_of_reduced_leaf_inputs0013 p hs ⟨hp,hc⟩
#print axioms official_p26_early_reduced0225
end RectangularH3.Backwards107
