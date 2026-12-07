import Mathlib

namespace ResearchVerification

/-- Exact signed partial budget for two-wide blocks. -/
theorem fullComponentPartialBudget (a h g q k : ℤ) :
    a * (h + 2*q) * (g + 2*q) - a*q*(a + h + g + 4*q - 2) - a*k =
      a*(h*g - (a-2-h-g)*q - k) := by
  ring

/-- At h+g=a-1 the full core quota is exactly the rounding slack. -/
theorem fullComponentOneFreeBudget (h g q k : ℤ) :
    let a := h+g+1
    let D := a*h*g-k*(2*a-3)
    (a*q+k)*(4*q+2*a-3) - a*(h+2*q)*(g+2*q) = (4*k-a)*q-D := by
  dsimp
  ring

end ResearchVerification

#print axioms ResearchVerification.fullComponentPartialBudget
#print axioms ResearchVerification.fullComponentOneFreeBudget
