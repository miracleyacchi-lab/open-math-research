import ResearchVerification.Friedland.SquareH2.SmallOddKnownAnchors
import ResearchVerification.Friedland.SquareH2.OddHead11_16

/-! Integrate the new literal decomposed anchor in the exact endpoint.
All other seeds and the large odd regions remain explicit premises. -/
namespace ResearchVerification.Friedland.SquareH2.SmallOddHeadAnchors

open SquareWidthAnchors SmallOddAnchorDispatch

def RemainingSeeds : Prop :=
  (∀ m : ℕ,m ∈ widths9 → m≠9 → m≠11 → BoundedSquare 9 m) ∧
  (∀ m : ℕ,m ∈ widths11 → m≠11 → m≠12 → m≠16 → BoundedSquare 11 m) ∧
  (∀ m : ℕ,m ∈ widths13 → BoundedSquare 13 m)

theorem remaining_of (h : RemainingSeeds) : SmallOddKnownAnchors.RemainingSeeds := by
  rcases h with ⟨h9,h11,h13⟩
  refine ⟨h9,?_,h13⟩
  intro m hm h0 h1
  by_cases h2 : m=16
  · subst m
    exact OddHead11_16.square_16
  · exact h11 m hm h0 h1 h2

theorem exact_of_remaining (hs : RemainingSeeds)
    (he : OddFiniteIntegration.LiteralExceptions)
    (hf : SquareH2Endpoint.OddFar) (hn : SquareH2Endpoint.OddNear) :
    H2AnchorEquivalence.H2Exact :=
  SmallOddKnownAnchors.exact_of_remaining (remaining_of hs) he hf hn

#print axioms exact_of_remaining

end ResearchVerification.Friedland.SquareH2.SmallOddHeadAnchors
