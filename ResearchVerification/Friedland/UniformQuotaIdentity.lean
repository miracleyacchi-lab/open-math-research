import Mathlib

namespace ResearchVerification.Friedland

/-- Exact signed budget identity used in the enlarged-core quota construction. -/
theorem uniformQuotaIdentity (s m h k : ℤ) :
    s * (h^2 - k - (s-1-h)*(m-h)) =
      k*(m-1) - ((s*(m-h)+k)*(m+s-1)-s*m^2) := by
  ring

end ResearchVerification.Friedland

#print axioms ResearchVerification.Friedland.uniformQuotaIdentity
