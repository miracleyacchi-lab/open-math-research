import Mathlib

namespace ResearchVerification.Friedland

-- Uncompiled arithmetic draft, not the geometric mixed-rank theorem.
theorem shared_row_budget (r L m v sigma s d : ℤ)
    (h₁ : r * L = m * v + sigma)
    (h₂ : 2 * v = s * L + d) :
    (r - s - 1) * L = (m - 2) * v + d + sigma - L := by
  linear_combination h₁ + h₂

end ResearchVerification.Friedland
#print axioms ResearchVerification.Friedland.shared_row_budget
