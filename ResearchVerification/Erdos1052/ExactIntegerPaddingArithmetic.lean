import Mathlib

namespace ResearchVerification

theorem integerPadding_factor (x : ℤ) :
    (x + 1) * (x ^ 2 - x + 1) = x ^ 3 + 1 := by ring

theorem integerPadding_step (c t : ℤ) :
    (1 + 2 * t * c) + 1 = 2 * (1 + t * c) := by ring

theorem integerPadding_leaf (x : ℤ) :
    (1 + 2 * (x - 1)) + 1 = 2 * x := by ring

end ResearchVerification

#print axioms ResearchVerification.integerPadding_factor
#print axioms ResearchVerification.integerPadding_step
#print axioms ResearchVerification.integerPadding_leaf
