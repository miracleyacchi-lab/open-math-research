import ResearchVerification.Friedland.SquareH2.SmallOddFinalTwo

/-! Retained auxiliary-arm proof at (9,21,21): one three-plane
with 27 own marks and three two-planes with 18 each. All labels
are singleton groups, so there is no collision correction.
Reuse the existing stronger overmark and pair local results. -/
namespace ResearchVerification.Friedland.SquareH2.SmallOddFinalOne

open SquareWidthAnchors

def rows : Array (Array ℕ) :=
  #[#[27,0,0,0,0,0,1,1,1],
    #[18,0,0,0,0,0,1,1,1],
    #[18,0,0,0,0,0,1,1,1],
    #[18,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : OddCountSchedule.Valid 4 21 (by decide) rows := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | omega | decide +kernel

theorem square_9_21 : BoundedSquare 9 21 :=
  OddFiniteIntegration.of_valid 4 21 (by decide) (by decide) (by decide) rows valid

/-- The exact official H2 now has only the retained torus anchor
as an explicit remaining input at source level. -/
theorem exact_of_torus (h : BoundedSquare 13 258) :
    H2AnchorEquivalence.H2Exact :=
  SmallOddFinalTwo.exact_of_last_two square_9_21 h

#print axioms square_9_21
#print axioms exact_of_torus

end ResearchVerification.Friedland.SquareH2.SmallOddFinalOne
