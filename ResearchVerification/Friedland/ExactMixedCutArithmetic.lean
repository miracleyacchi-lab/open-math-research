import Mathlib

namespace ResearchVerification
namespace Friedland

/-- A cut with all supplies available has deficit at most the total excess. -/
theorem exactMixedCutAllSupply (R d dc E : ℤ) (h : d + dc = R + E) (hc : 0 ≤ dc) :
    R - d ≥ -E := by
  linarith

/-- The partial-cut expression is bounded by its value at V-1. -/
theorem exactMixedCutPartial (A B V L k : ℤ) (hA : A ≤ V - 1) (hk : k ≤ L) :
    k * (A + 1) - L * (A + B - V) ≥ k * V - L * (B - 1) := by
  have h := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hA)
  nlinarith

/-- Removing pure arms preserves the sharp dimension-count upper bound. -/
theorem exactMixedDeletion (s D L S j c : ℤ) (h : c ≤ s * D - L * S)
    : c + s * j ≤ s * (D + j) - L * S := by
  nlinarith

end Friedland
end ResearchVerification

#print axioms ResearchVerification.Friedland.exactMixedCutAllSupply
#print axioms ResearchVerification.Friedland.exactMixedCutPartial
#print axioms ResearchVerification.Friedland.exactMixedDeletion
