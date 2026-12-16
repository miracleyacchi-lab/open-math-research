import Wave18Reduce
import MidSplitClipCovered
import Q13TerminalFixed20

namespace RectangularH3.SubmissionWave20
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18

def NewMiddle (a b c : ℕ) : Prop :=
  (a=13 ∧ b=13 ∧ c=30) ∨ Packet.SplitClip.certified a b c

theorem new_middle_grid {a b c : ℕ} (h : NewMiddle a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | h
  · exact QuotientBinary.seed_13_13_30_window
  · exact Packet.SplitClip.certified_grid h

abbrev LongRemaining20 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → GridSpan a b c (expected a b c)

theorem long_twenty_exact : SubmissionWave18.LongOpen ↔ LongRemaining20 := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn
    by_cases hx : NewMiddle a b c
    · exact new_middle_grid hx
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hx

#print axioms new_middle_grid
#print axioms long_twenty_exact
end RectangularH3.SubmissionWave20
