import EvenOwnerTwoAltCut0143
import ReducedLeafInputs0013

namespace RectangularH3.Backwards107

def p25EarlyGuard0143 (a b c : Nat) : Prop :=
  scopeAfterEvenOwnerTwoAlt0143 a b c ∧
  Cap scopeAfterEvenOwnerTwoAlt0143 a b c

/-- Exact remaining obligations on the real P25 early root, with overlapping early
and smallDeficit handled first. This is an equivalence, not a proof of the
geometric inputs. -/
theorem official_p25_early_reduced0143 : H3Exact ↔ ReducedLeafInputs0013 p25EarlyGuard0143 := by
  constructor
  · intro h
    have hE := official_after_even_owner_two_alt0143.mp h
    constructor <;> intro a b c hs hq <;> intros <;>
      exact hE a b c hs hq.1 hq.2
  · intro p
    apply official_after_even_owner_two_alt0143.mpr
    intro a b c hs hp hc
    exact grid_of_reduced_leaf_inputs0013 p hs ⟨hp,hc⟩
#print axioms official_p25_early_reduced0143
end RectangularH3.Backwards107
