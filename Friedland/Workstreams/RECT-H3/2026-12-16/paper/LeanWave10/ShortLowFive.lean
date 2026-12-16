import ShortFive
import ShortPlanes

namespace RectangularH3.SubmissionWave10
theorem shortThroughFive (a b c : ℕ) (ha : a≤5)
    (h : Strict a b c) (hc : c≤L a b) : GridSpan a b c (expected a b c) := by
  have hA := h.first
  by_cases h5 : a=5
  · subst a
    exact G59.short_five_all h hc
  have h4 : a=4 := by omega
  subst a
  by_cases he : c=L 4 b
  · exact ShortJoint.diagonal_all (by decide) (by have := h.ordered₁; omega) he
  exact ShortPlanes.four_short_grid b c h.ordered₁ h.ordered₂ (by omega)

#print axioms shortThroughFive
end RectangularH3.SubmissionWave10
