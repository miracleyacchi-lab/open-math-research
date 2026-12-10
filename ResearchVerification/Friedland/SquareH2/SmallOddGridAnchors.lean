import ResearchVerification.Friedland.SquareH2.SmallOddHeadAnchors
import ResearchVerification.Friedland.SquareH2.GridAnchor7
import ResearchVerification.Friedland.SquareH2.GridAnchor9
import ResearchVerification.Friedland.SquareH2.GridAnchor11

/-! The exact three final odd anchors in the retained small-axis
width dispatch, using the common distinguished-cell construction. -/
namespace ResearchVerification.Friedland.SquareH2.SmallOddGridAnchors

open SquareWidthAnchors SmallOddAnchorDispatch

def RemainingSeeds : Prop :=
  (∀ m : ℕ,m ∈ widths9 → m≠9 → m≠11 → m≠217 → BoundedSquare 9 m) ∧
  (∀ m : ℕ,m ∈ widths11 → m≠11 → m≠12 → m≠16 → m≠441 → BoundedSquare 11 m) ∧
  (∀ m : ℕ,m ∈ widths13 → m≠781 → BoundedSquare 13 m)

theorem remaining_of (h : RemainingSeeds) : SmallOddHeadAnchors.RemainingSeeds := by
  rcases h with ⟨h9,h11,h13⟩
  refine ⟨?_,?_,?_⟩
  · intro m hm h0 h1
    by_cases h2 : m=217
    · subst m
      exact GridAnchor7.square
    · exact h9 m hm h0 h1 h2
  · intro m hm h0 h1 h2
    by_cases h3 : m=441
    · subst m
      exact GridAnchor9.square
    · exact h11 m hm h0 h1 h2 h3
  · intro m hm
    by_cases h0 : m=781
    · subst m
      exact GridAnchor11.square
    · exact h13 m hm h0

theorem exact_of_remaining (hs : RemainingSeeds)
    (he : OddFiniteIntegration.LiteralExceptions)
    (hf : SquareH2Endpoint.OddFar) (hn : SquareH2Endpoint.OddNear) :
    H2AnchorEquivalence.H2Exact :=
  SmallOddHeadAnchors.exact_of_remaining (remaining_of hs) he hf hn

#print axioms exact_of_remaining

end ResearchVerification.Friedland.SquareH2.SmallOddGridAnchors
