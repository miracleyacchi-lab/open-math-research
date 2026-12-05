import Mathlib

namespace ResearchVerification.Erdos1052

/-- Arithmetic step from an adequately large charged packet to the quadratic cap. -/
theorem chargedOrderQuadratic_cap (b u d B : ℕ)
    (hu : u ≤ d * d) (hB : b * d ≤ B) : (b * u) * b ≤ B * B := by
  calc
    (b * u) * b ≤ (b * (d * d)) * b :=
      Nat.mul_le_mul_right b (Nat.mul_le_mul_left b hu)
    _ = (b * d) * (b * d) := by ring
    _ ≤ B * B := Nat.mul_le_mul hB hB

/-- Omission of a block no larger than the retained product. -/
theorem chargedOrderQuadratic_omit (u q d : ℕ)
    (hu : u = q * d) (hq : q ≤ d) : u ≤ d * d := by
  rw [hu]
  exact Nat.mul_le_mul_right d hq

/-- Strict comparison used in the mandatory-parent inequality. -/
theorem chargedOrderQuadratic_parent (x : ℚ) (hx : 0 < x)
    (hxsmall : x < 1 / 19) :
    1 - 23 * x / 24 + 5 * x^2 / 24 > 1 - x + x^2 := by
  have h := mul_pos hx (show 0 < 1 - 19 * x by linarith)
  nlinarith

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.chargedOrderQuadratic_cap
#print axioms ResearchVerification.Erdos1052.chargedOrderQuadratic_omit
#print axioms ResearchVerification.Erdos1052.chargedOrderQuadratic_parent
