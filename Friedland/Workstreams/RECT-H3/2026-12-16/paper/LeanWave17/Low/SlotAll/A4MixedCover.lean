import A4MixedExact
import MixedFirstGap
import ShortFourFive

/-! Reuse the checked short-axis theorem and first long gap without
rebuilding them. This file adds a single dispatch to the firstAxes input. -/
namespace RectangularH3.SubmissionWave17
open OneSided
theorem four_initial {b c : ℕ} (hs : Strict 4 b c) (hc : c ≤ b+4) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases h : c ≤ L 4 b
  · exact G59.short_four hs h
  have he : c=b+3 ∨ c=b+4 := by unfold L at h;omega
  rcases he with h3|h4
  · rw [h3];exact a4_first_gap b hs.ordered₁
  · rw [h4];exact Twin.Mixed.second_gap_all b hs.ordered₁

theorem four_initial_span {b c : ℕ} (hs : Strict 4 b c) (hc : c ≤ b+4) :
    SpanAt 4 b c :=
  G59.complex_of_grid (four_initial hs hc)

#print axioms four_initial
#print axioms four_initial_span
end RectangularH3.SubmissionWave17
