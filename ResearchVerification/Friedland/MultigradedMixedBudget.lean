import Mathlib

namespace ResearchVerification.Friedland

/-- Signed dimension budget of the simultaneous two-pencil coefficient test. -/
theorem multigradedTwoPencilBudget (d₁ d₂ n₁ n₂ h : ℤ) :
    h * (d₁ + 1) * (d₂ + 1) -
        (n₁ * d₁ * (d₂ + 1) + n₂ * (d₁ + 1) * d₂) =
      (h - d₁ - d₂) * (d₁ + 1) * (d₂ + 1) +
        d₁ * (d₂ + 1) * (d₁ + 1 - n₁) +
        d₂ * (d₁ + 1) * (d₂ + 1 - n₂) := by
  ring

end ResearchVerification.Friedland
