import Mathlib

namespace ResearchVerification

-- Uncompiled arithmetic helper; not the H2 theorem.
theorem flat_packet_tail_envelope (x : ℚ) (hx : 0 ≤ x)
    (hsmall : x ≤ (1 : ℚ) / 65536) :
    x * (1 - (1 : ℚ) / 384) / (1 - x) + x ^ 2 ≤ x * (1 - (1 : ℚ) / 768) := by
  have hpos : 0 < 1 - x := by linarith
  have hh : x * x ≤ x * ((1 : ℚ) / 65536) := mul_le_mul_of_nonneg_left hsmall hx
  have hc : 0 ≤ x ^ 3 := pow_nonneg hx _
  have haux : x * (1 - (1 : ℚ) / 384) ≤
      (x * (1 - (1 : ℚ) / 768) - x ^ 2) * (1 - x) := by
    nlinarith [hh, hc]
  have hdiv := (div_le_iff₀ hpos).2 haux
  linarith

#print axioms flat_packet_tail_envelope
end ResearchVerification
