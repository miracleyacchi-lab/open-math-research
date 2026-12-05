import Mathlib

namespace ResearchVerification.Friedland.FourierJetBudget

/-- Coefficient count after the marked diagonal and both arms are imposed. -/
theorem coefficient_budget (a b k w : ℤ) :
    w * (a - k) * (b - k) + (w - 1) * k * (a + b - 2 * k) +
      (w - 2) * k * (k - 1) = w * (a * b - k) - k * (a + b - 2) := by
  ring

/-- Number of full coefficient probes when the selected marks come in groups of width w. -/
theorem divisible_probe_budget (a b w h : ℤ) :
    w * ((a - w * h) * (b - w * h) +
      (w - 1) * h * (a + b - 2 * (w * h)) +
      (w - 2) * h * (w * h - 1)) =
      w * (a * b - w * h) - w * h * (a + b - 2) := by
  ring

/-- Count of all constraints including the background scalar marks. -/
theorem residual_budget (a b k w r : ℤ) :
    (w * (a * b - k) - k * (a + b - 2)) - w * (r - k) =
      w * (a * b - r) - k * (a + b - 2) := by
  ring

end ResearchVerification.Friedland.FourierJetBudget
