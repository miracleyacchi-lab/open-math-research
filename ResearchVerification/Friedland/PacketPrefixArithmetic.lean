import Mathlib

namespace ResearchVerification.Friedland

/-- The literal packet has exactly as many scalar variables as equations. -/
theorem packetPrefixSquare (k : ℤ) :
    k + (k - 1) * (k - 1) = k * (k - 1) + 1 := by
  ring

/-- A prefix of the virtual background probes does not exceed a color capacity. -/
theorem packetPrefixCapacity (d0 N P e : ℤ)
    (hN : N ≤ P) (hd : P + e ≤ d0) : e ≤ d0 - N := by
  omega

/-- If arbitrary-size source groups are evaluated through a single form, the
    ambient dimension alone can be less than the number of supported rows. -/
theorem packetConstantCoefficientGap (a : ℤ) :
    a * a - (a + 6) < a * (a - 1) := by
  nlinarith

end ResearchVerification.Friedland
