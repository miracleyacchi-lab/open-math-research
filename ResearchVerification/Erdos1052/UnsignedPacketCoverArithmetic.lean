import Mathlib

namespace ResearchVerification
namespace Erdos1052

/-- Arithmetic gap used after separating the first non-unary edge. -/
theorem unsignedPacketParentGap (x : ℚ) (hx : 0 < x) (hs : x ≤ 1 / 128) :
    1 - x + 2 * x ^ 2 < (1 - 5 * x / 8) * (1 - x / 3) := by
  have h : 0 < 1 - 43 * x := by linarith
  nlinarith [mul_pos hx h]

/-- The two rational envelopes used in the zero-charge packet argument. -/
theorem unsignedPacketTailGap (x : ℚ) (hx : 0 < x) (hs : x ≤ 1 / 128) :
    1 - x + 2 * x ^ 2 < 1 - 2 * x / 3 := by
  have h : 0 < 1 - 6 * x := by linarith
  nlinarith [mul_pos hx h]

/-- Counting complete four-layer charge blocks. -/
theorem unsignedPacketMultiplicity (j c : ℕ) (h : (j + 3) / 4 ≤ c) :
    j ≤ 4 * c := by
  omega

end Erdos1052
end ResearchVerification

#print axioms ResearchVerification.Erdos1052.unsignedPacketParentGap
#print axioms ResearchVerification.Erdos1052.unsignedPacketTailGap
#print axioms ResearchVerification.Erdos1052.unsignedPacketMultiplicity
