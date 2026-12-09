import Mathlib

namespace ResearchVerification.Erdos1052

/-- Arithmetic component of the scale-eight reciprocal tail estimate.
    Candidate only until compiled in the pinned environment. -/
theorem scaleEight_tail_gap (x : ℚ) (hx : 0 < x)
    (hsmall : x ≤ 1 / 1048576) :
    x * (1 - 1 / 384) / (1 - x) + x ^ 2 < x * (1 - x) := by
  have hd : 0 < 1 - x := by linarith
  have haux : (1 - 1 / 384 : ℚ) < (1 - 2 * x) * (1 - x) := by
    nlinarith [sq_nonneg x]
  have hh : x * (1 - 1 / 384) / (1 - x) < x * (1 - 2 * x) := by
    apply (div_lt_iff₀ hd).2
    calc
      x * (1 - 1 / 384) < x * ((1 - 2 * x) * (1 - x)) :=
        mul_lt_mul_of_pos_left haux hx
      _ = x * (1 - 2 * x) * (1 - x) := by ring
  nlinarith

#print axioms scaleEight_tail_gap

end ResearchVerification.Erdos1052
