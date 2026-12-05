import Mathlib

namespace ResearchVerification
namespace Erdos1052.CorePacketReciprocity

/-- Uniform error for the remaining odd-exponent factors. -/
theorem uniform_tail_error (z s : ℚ) (hz : 0 ≤ z) (hz' : z ≤ 1 / 8)
    (_hs : 0 ≤ s) (hs' : s ≤ 4 * z / 3) :
    s / (1 - s) ≤ 2 * z := by
  have hp : 0 < 1 - s := by linarith
  apply (div_le_iff₀ hp).2
  have hm : 0 ≤ z * (1 / 6 - s) := mul_nonneg hz (by linarith)
  nlinarith

/-- Multiplying reciprocal transfer bounds cancels their common positive factor. -/
theorem reciprocal_transfer (A B C D t : ℚ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (_ht : 0 < t) (h₁ : B ≤ A * t) (h₂ : D * t ≤ C) :
    B * D ≤ A * C := by
  calc
    B * D ≤ (A * t) * D := mul_le_mul_of_nonneg_right h₁ hD
    _ = A * (D * t) := by ring
    _ ≤ A * C := mul_le_mul_of_nonneg_left h₂ hA

end Erdos1052.CorePacketReciprocity
end ResearchVerification

#print axioms ResearchVerification.Erdos1052.CorePacketReciprocity.uniform_tail_error
#print axioms ResearchVerification.Erdos1052.CorePacketReciprocity.reciprocal_transfer
