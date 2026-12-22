import OddT2Actual6713AfterBelowThreeCut2333
import ReducedLeafInputs0013

namespace RectangularH3.Backwards107

def p21Guard0013 (a b c : Nat) : Prop :=
  scopeAfterOddT2Residual67132253 a b c ∧
  Cap scopeAfterOddT2Residual67132253 a b c

/-- Exact remaining obligations on the real P21 root, with overlapping early
and smallDeficit handled first. This is an equivalence, not a proof of the
geometric inputs. -/
theorem official_p21_reduced0013 : H3Exact ↔ ReducedLeafInputs0013 p21Guard0013 := by
  constructor
  · intro h
    have hE := official_after_odd_t2_residual_6713_2253.mp h
    constructor <;> intro a b c hs hq <;> intros <;>
      exact hE a b c hs hq.1 hq.2
  · intro p
    apply official_after_odd_t2_residual_6713_2253.mpr
    intro a b c hs hp hc
    exact grid_of_reduced_leaf_inputs0013 p hs ⟨hp,hc⟩
#print axioms official_p21_reduced0013
end RectangularH3.Backwards107
