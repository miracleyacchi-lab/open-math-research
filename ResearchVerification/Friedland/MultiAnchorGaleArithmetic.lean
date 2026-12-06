import Mathlib

namespace ResearchVerification
namespace Friedland
namespace MultiAnchorGaleArithmetic

/-- Signed coordinate-kernel budget, before taking positive parts. -/
theorem signed_budget (b m d n k Q : ℤ) (hQ : Q = b + m + d) :
    (n - k) * Q - n * b - n * m = n * d - k * Q := by
  rw [hQ]
  ring

/-- At perfect budget the signed sum equals the available graph-row capacity. -/
theorem perfect_budget (n k d D Q g : ℤ)
    (hD : D = Q + g) (h : n * d = k * D) :
    n * d - k * Q = k * g := by
  rw [h, hD]
  ring

/-- Total low/high-coordinate demand in the uniform-direction family. -/
theorem family_route (m a p j lo hi : ℤ)
    (hlo : lo = m * j) (hhi : hi = a - p - (m - 2) * j) :
    m * hi + (m - 2) * lo = m * (a - p) := by
  rw [hlo, hhi]
  ring

end MultiAnchorGaleArithmetic
end Friedland
end ResearchVerification

#print axioms ResearchVerification.Friedland.MultiAnchorGaleArithmetic.signed_budget
#print axioms ResearchVerification.Friedland.MultiAnchorGaleArithmetic.perfect_budget
#print axioms ResearchVerification.Friedland.MultiAnchorGaleArithmetic.family_route
