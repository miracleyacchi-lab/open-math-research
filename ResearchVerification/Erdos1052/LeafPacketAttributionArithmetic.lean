import Mathlib

namespace ResearchVerification

/-- The one-step cross-multiplied inequality for an upward forest path. -/
theorem leafPacketAttribution_pathStep (p r : ℚ) (hp : 1 < p)
    (hr : 2 * p - 1 ≤ r) :
    (p + 1) * (r + 1) * (p - 1) ≤ (p + 1) * p * (r - 1) := by
  have h := mul_nonneg (show 0 ≤ p + 1 by linarith)
    (show 0 ≤ r - 2 * p + 1 by linarith)
  nlinarith

/-- Finite-product lower estimate used to combine leaf paths. -/
theorem leafPacketAttribution_productStep (s t : ℚ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    1 - (s + t) ≤ (1 - s) * (1 - t) := by
  nlinarith [mul_nonneg hs ht]

/-- A sum smaller than half the target gap cannot supply that gap. -/
theorem leafPacketAttribution_inverseGap (s g : ℚ) (hs : 0 ≤ s)
    (hg : 0 < g) (hg1 : g < 1) (hsg : 2 * s ≤ g) : s / (1 - s) < g := by
  have hd : 0 < 1 - s := by linarith
  apply (div_lt_iff₀ hd).2
  by_cases hz : s = 0
  · simpa [hz] using hg
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
    have hm := mul_pos hs' (show 0 < 1 - g by linarith)
    nlinarith

end ResearchVerification

#print axioms ResearchVerification.leafPacketAttribution_pathStep
#print axioms ResearchVerification.leafPacketAttribution_productStep
#print axioms ResearchVerification.leafPacketAttribution_inverseGap
