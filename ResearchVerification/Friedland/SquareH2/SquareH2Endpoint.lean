import ResearchVerification.Friedland.H2AnchorEquivalence
import ResearchVerification.Friedland.SquareH2.EvenAnalyticClosure
import ResearchVerification.Friedland.SquareH2.OddFiniteIntegration

/-! The exact registered square H2 interface. Keep only the remaining
small-odd and large-odd inputs explicit; do not silently identify an
uncompiled source theorem with a verified official submission. -/

namespace ResearchVerification.Friedland.SquareH2.SquareH2Endpoint

open SquareWidthAnchors

def SmallOdd : Prop :=
  ∀ a m : ℕ,(a=9 ∨ a=11 ∨ a=13) → a ≤ m → BoundedSquare a m

def OddFar : Prop :=
  ∀ a m : ℕ,27 ≤ a → a%2=1 → 2*a ≤ m → BoundedSquare a m

def OddNear : Prop :=
  ∀ a m : ℕ,39 ≤ a → a%2=1 → a ≤ m → m < 2*a → BoundedSquare a m

theorem exact_of_remaining (hs : SmallOdd)
    (he : OddFiniteIntegration.LiteralExceptions) (hf : OddFar) (hn : OddNear) :
    H2AnchorEquivalence.H2Exact := by
  intro a m ha hm _ hex h5 h6 h7
  by_cases h3 : a=3
  · subst a
    exact ThreeSliceAllWidths.official_three m hm hex
  · by_cases heven : a%2=0
    · exact EvenAnalyticClosure.all_even a m (by omega) heven h6 hm
    · have ho : a%2=1 := by omega
      by_cases hsmall : a < 15
      · exact hs a m (by omega) hm
      · exact OddFiniteIntegration.all_large_odd he hf hn a m (by omega) ho hm

#print axioms exact_of_remaining

end ResearchVerification.Friedland.SquareH2.SquareH2Endpoint
