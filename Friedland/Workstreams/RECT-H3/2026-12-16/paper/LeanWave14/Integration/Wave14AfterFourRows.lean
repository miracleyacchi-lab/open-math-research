import Wave14FinalBranches
import MixedFirstGap

namespace RectangularH3.SubmissionWave14

def FourFirstGap (a b c : ℕ) : Prop := a=4 ∧ c=b+3

structure AfterFourRows : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightRemaining
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    GridSpan a b c (expected a b c)

theorem exact_iff_after_four_rows : H3Exact ↔ AfterFourRows := by
  constructor
  · intro h
    have H := exact_iff_final_branches.mp h
    exact ⟨H.short39,H.short70,H.shortEight,H.shortAbove,
      fun a b c hs hr hc hd _ => H.near a b c hs hr hc hd,H.long⟩
  · intro h
    apply exact_iff_final_branches.mpr
    refine ⟨h.short39,h.short70,h.shortEight,h.shortAbove,?_,h.long⟩
    intro a b c hs hr hc hd
    by_cases h4 : FourFirstGap a b c
    · obtain ⟨rfl,rfl⟩ := h4
      exact OneSided.a4_first_gap b hs.ordered₁
    · exact h.near a b c hs hr hc hd h4

#print axioms exact_iff_after_four_rows
end RectangularH3.SubmissionWave14
