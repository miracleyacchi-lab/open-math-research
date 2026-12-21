import OfficialAdaptiveSecond2258

namespace RectangularH3.Backwards107

/-- Exact interval-and-slack input of the already verified axis-graph
construction. It need not satisfy the old Case3a route cutoffs. -/
def remainderActualHit2258 (a b c : Nat) : Prop :=
  let d := deficit a b c - L a b
  3 ≤ d ∧ 2*d ≤ L a b ∧
  (expected a b c-c)*(L a b%d) ≤ expected a b c*L a b-deficit a b c*c

theorem valid_remainder_actual_2258 : Valid remainderActualHit2258 := by
  intro a b c hs h
  let d := deficit a b c-L a b
  obtain ⟨hd,hL,hslack⟩ := h
  have hE : deficit a b c = L a b+d := by
    change 3 ≤ deficit a b c-L a b at hd
    dsimp [d]
    omega
  exact AxisGraph.strict_remainder hs hd hE hL hslack

abbrev scopeAfterAdaptiveRemainder2258 :=
  afterHit scopeAfterAdaptiveSecond2258 remainderActualHit2258

theorem official_after_adaptive_remainder_2258 :
    H3Exact ↔ Ends scopeAfterAdaptiveRemainder2258 :=
  official_after_adaptive_second_2258.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_remainder_actual_2258)).trans all_iff_ends)

#print axioms valid_remainder_actual_2258
#print axioms official_after_adaptive_remainder_2258
end RectangularH3.Backwards107
