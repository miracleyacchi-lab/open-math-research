import Mathlib

namespace ResearchVerification

/-- The regular pure unary transition table modulo five. -/
theorem monotoneFive_transition (x m : ℕ)
    (hx₁ : 1 ≤ x) (hx₂ : x ≤ 3) (hm : m = 2 ∨ m = 3)
    (hy₁ : 1 ≤ (m * x + 4) % 5) (hy₂ : (m * x + 4) % 5 ≤ 3) :
    (x = 1 ∧ m = 2 ∧ (m * x + 4) % 5 = 1) ∨
    (x = 1 ∧ m = 3 ∧ (m * x + 4) % 5 = 2) ∨
    (x = 2 ∧ m = 2 ∧ (m * x + 4) % 5 = 3) ∨
    (x = 3 ∧ m = 3 ∧ (m * x + 4) % 5 = 3) := by
  rcases hm with rfl | rfl <;> interval_cases x <;> norm_num at *

end ResearchVerification
