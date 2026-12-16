import Wave14ShortSeedBudget
import Wave14ShortEight

namespace RectangularH3.SubmissionWave14

/-- An exact set of obligations for this strategy. The finite seed fields
have no additional general-position premise. The three broad fields are
separate substantive proof obligations, not numeric accounting tests. -/
structure FinalBranches : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightRemaining
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    GridSpan a b c (expected a b c)

theorem exact_iff_final_branches : H3Exact ↔ FinalBranches := by
  constructor
  · intro h
    have H := exact_iff_by_seeds.mp h
    exact ⟨H.short39,H.short70,short_eight_necessity h,
      fun a u ha => H.shortAbove a u (by omega),H.near,H.long⟩
  · intro h
    apply exact_iff_outstanding.mpr
    refine ⟨h.short39,h.short70,?_,h.near,h.long⟩
    intro a b c hs _ hc _
    apply SubmissionWave10.short_of_low_and_seeds ?_ h.shortAbove a b c hs hc
    intro a b c han hs hc
    by_cases h8 : a=8
    · subst a
      exact short_eight_of_nine h.shortEight hs hc
    · exact G59.short_first_le_seven_of_two_perfect_seeds h.short39 h.short70 hs (by omega) hc

#print axioms exact_iff_final_branches
end RectangularH3.SubmissionWave14
