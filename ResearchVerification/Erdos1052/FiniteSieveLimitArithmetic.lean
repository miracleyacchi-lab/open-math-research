import Mathlib

namespace ResearchVerification

/-- Gap-versus-width comparison for the logarithmic interval-cover argument.
The logarithmic derivative bounds and nested-box argument are not formalized here. -/
theorem finiteSieve_interval_overlap (δ g w B k : ℝ)
    (hw0 : 0 ≤ w) (hgap : g ≤ 2 * δ) (hw : δ ≤ B * w)
    (hk : 2 * B ≤ k) : g ≤ k * w := by
  calc
    g ≤ 2 * δ := hgap
    _ ≤ (2 * B) * w := by nlinarith only [hw]
    _ ≤ k * w := mul_le_mul_of_nonneg_right hk hw0

#print axioms finiteSieve_interval_overlap

end ResearchVerification
