import Mathlib

namespace ResearchVerification.Friedland

/-- The integer budget for private and shared receiver groups. The strict
    inequality is the usual upper rounding inequality for `w = ceil(f*h/e)`. -/
theorem multiReceiverBudget (e q h f k w : ℕ)
    (hcap : f * (e * (q + 1) + h) ≤ k * e)
    (hceil : w * e < f * h + e) :
    f * (q + 1) + w ≤ k := by
  by_contra hn
  have hle : k + 1 ≤ f * (q + 1) + w := by omega
  have hm := Nat.mul_le_mul_right e hle
  have hid : (f * (q + 1) + w) * e + f * h =
      f * (e * (q + 1) + h) + w * e := by ring
  have hid2 : (k + 1) * e = k * e + e := by ring
  omega

#print axioms multiReceiverBudget

end ResearchVerification.Friedland
