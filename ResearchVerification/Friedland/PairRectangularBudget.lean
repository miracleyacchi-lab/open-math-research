import Mathlib

namespace ResearchVerification

/-- The signed residual of balanced two-dimensional groups, before mixed long arms. -/
theorem pair_rectangular_signed_budget (s b c r t k : ℤ)
    (hr : r = s * t + k) :
    s * (2*b*c - (b+c-2)*t - 2*r) =
      2*s*b*c - r*(2*s+b+c-2) + k*(b+c-2) := by
  rw [hr]
  ring

/-- Overmarking a two-dimensional group creates the exact signed overlap. -/
theorem pair_rectangular_overmark_budget (b c t : ℤ) :
    (2*b-t)*(c-t) = 2*b*c - t*(b+c) + t*(t-b) := by
  ring

end ResearchVerification
