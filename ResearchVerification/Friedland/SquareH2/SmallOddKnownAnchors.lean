import ResearchVerification.Friedland.SquareH2.SmallOddAnchorDispatch
import ResearchVerification.Friedland.SquareH2.OddLiteral99
import ResearchVerification.Friedland.SquareH2.OddLiteral911
import ResearchVerification.Friedland.SquareH2.OddLiteral11_11
import ResearchVerification.Friedland.SquareH2.OddLiteral11_12

/-! Remove four literal finite inputs from the small-odd endpoint.
The remaining 45 finite obligations and the large odd regions are
explicit assumptions, not new axioms or claims of closure. -/
namespace ResearchVerification.Friedland.SquareH2.SmallOddKnownAnchors

open SquareWidthAnchors SmallOddAnchorDispatch

def RemainingSeeds : Prop :=
  (∀ m : ℕ, m ∈ widths9 → m ≠ 9 → m ≠ 11 → BoundedSquare 9 m) ∧
  (∀ m : ℕ, m ∈ widths11 → m ≠ 11 → m ≠ 12 → BoundedSquare 11 m) ∧
  (∀ m : ℕ, m ∈ widths13 → BoundedSquare 13 m)

theorem seeds_of_remaining (h : RemainingSeeds) : Seeds := by
  rcases h with ⟨h9,h11,h13⟩
  refine ⟨?_,?_,h13⟩
  · intro m hm
    by_cases h0 : m=9
    · subst m
      exact OddLiteral99.square_9
    · by_cases h1 : m=11
      · subst m
        exact OddLiteral911.square_11
      · exact h9 m hm h0 h1
  · intro m hm
    by_cases h0 : m=11
    · subst m
      exact OddLiteral11_11.square_11
    · by_cases h1 : m=12
      · subst m
        exact OddLiteral11_12.square_12
      · exact h11 m hm h0 h1

theorem exact_of_remaining (hs : RemainingSeeds)
    (he : OddFiniteIntegration.LiteralExceptions)
    (hf : SquareH2Endpoint.OddFar) (hn : SquareH2Endpoint.OddNear) :
    H2AnchorEquivalence.H2Exact :=
  SmallOddAnchorDispatch.exact_of_seeds (seeds_of_remaining hs) he hf hn

#print axioms seeds_of_remaining
#print axioms exact_of_remaining

end ResearchVerification.Friedland.SquareH2.SmallOddKnownAnchors
