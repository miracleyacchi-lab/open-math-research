import MatchingZeroExcessFamily
import MatchingCovers

namespace RectangularH3.SubmissionWave14
open Boundary.Matching

def SlicedOrientation (a b c r : ℕ) : Prop :=
  ∃ t q d, MatchingCaseThree.ExactDonorBudget a b c r t q d

theorem grid_sliced_orientation {a b c r : ℕ} (h : SlicedOrientation a b c r) :
    GridSpan a b c r := by
  obtain ⟨t,q,d,h⟩ := h
  exact grid_of_exact_donor_budget h

def SlicedZero (a b c : ℕ) : Prop :=
  let r := expected a b c
  (SlicedOrientation a b c r ∨ SlicedOrientation a c b r) ∨
  (SlicedOrientation b a c r ∨ SlicedOrientation b c a r) ∨
  (SlicedOrientation c a b r ∨ SlicedOrientation c b a r)

theorem grid_sliced_zero {a b c : ℕ} (h : SlicedZero a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with (h|h)|(h|h)|(h|h)
  · exact grid_sliced_orientation h
  · exact swap_last (grid_sliced_orientation h)
  · exact swap_first (grid_sliced_orientation h)
  · exact swap_first (swap_last (grid_sliced_orientation h))
  · exact swap_last (swap_first (grid_sliced_orientation h))
  · exact swap_last (swap_first (swap_last (grid_sliced_orientation h)))

#print axioms grid_sliced_zero
end RectangularH3.SubmissionWave14
