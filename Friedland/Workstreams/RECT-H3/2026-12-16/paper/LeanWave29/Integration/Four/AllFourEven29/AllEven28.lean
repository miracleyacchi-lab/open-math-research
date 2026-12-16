import ActualEven28
import ShortFourFive

/-! All first-axis-four strict formats at even critical rank. -/
namespace RectangularH3.Four.Bins.Shape.Opposite

theorem even_all {b c : ℕ} (h : Strict 4 b c) (he : expected 4 b c % 2=0) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases hc : c≤L 4 b
  · exact G59.short_four h hc
  exact even_long b c h.ordered₁ (by unfold L at hc;omega) (Nat.le_of_lt h.upper) he

#print axioms even_all
end RectangularH3.Four.Bins.Shape.Opposite
