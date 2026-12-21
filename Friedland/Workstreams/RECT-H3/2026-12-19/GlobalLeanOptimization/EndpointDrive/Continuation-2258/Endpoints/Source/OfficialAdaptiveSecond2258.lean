import OfficialAdaptiveBalancedQuota2258
import OfficialOddSecond2258

namespace RectangularH3.Backwards107

/-- The accepted integer geometry does not depend on the old half-width
route guard. Keep its actual natural-number slack requirement. -/
def integerSecondActualHit2258 (a b c : Nat) : Prop :=
  13 ≤ a ∧ deficit a b c = L a b+2 ∧
  (expected a b c-c)*(L a b%2) ≤ expected a b c*L a b-deficit a b c*c

theorem valid_integer_second_actual_2258 : Valid integerSecondActualHit2258 := by
  rintro a b c hs ⟨ha,hE,hslack⟩
  exact AxisGraph.strict_two_grid hs ha hE hslack

def secondActualHit2258 (a b c : Nat) : Prop :=
  oddSecondActualHit2258 a b c ∨ integerSecondActualHit2258 a b c

theorem valid_second_actual_2258 : Valid secondActualHit2258 := by
  rintro a b c hs (ho | he)
  · exact valid_odd_second_actual_2258 hs ho
  · exact valid_integer_second_actual_2258 hs he

abbrev scopeAfterAdaptiveSecond2258 :=
  afterHit scopeAfterAdaptiveBalanced2258 secondActualHit2258

theorem official_after_adaptive_second_2258 :
    H3Exact ↔ Ends scopeAfterAdaptiveSecond2258 :=
  official_after_adaptive_balanced_quota_2258.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_second_actual_2258)).trans all_iff_ends)

#print axioms valid_integer_second_actual_2258
#print axioms valid_second_actual_2258
#print axioms official_after_adaptive_second_2258
end RectangularH3.Backwards107
