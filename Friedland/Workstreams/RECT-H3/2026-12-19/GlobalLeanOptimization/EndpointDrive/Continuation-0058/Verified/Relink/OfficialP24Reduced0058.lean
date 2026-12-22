import EvenSmallShortCut0058
import ReducedLeafInputs0013

namespace RectangularH3.Backwards107

def p24Guard0058 (a b c : Nat) : Prop :=
  scopeAfterEvenSmallShort0058 a b c ∧
  Cap scopeAfterEvenSmallShort0058 a b c

/-- Exact remaining obligations on the real P24 root, with overlapping early
and smallDeficit handled first. This is an equivalence, not a proof of the
geometric inputs. -/
theorem official_p24_reduced0058 : H3Exact ↔ ReducedLeafInputs0013 p24Guard0058 := by
  constructor
  · intro h
    have hE := official_after_even_small_short0058.mp h
    constructor <;> intro a b c hs hq <;> intros <;>
      exact hE a b c hs hq.1 hq.2
  · intro p
    apply official_after_even_small_short0058.mpr
    intro a b c hs hp hc
    exact grid_of_reduced_leaf_inputs0013 p hs ⟨hp,hc⟩
#print axioms official_p24_reduced0058
end RectangularH3.Backwards107
