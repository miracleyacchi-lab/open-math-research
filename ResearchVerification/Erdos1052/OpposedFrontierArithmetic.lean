import Mathlib

namespace ResearchVerification

/-- Cross-multiplied comparison of the first prime with a later path
whose first label is at least four times as large after adding one. -/
theorem opposedFrontierWideGap (p q : ℤ) (hq : 4 * p + 3 ≤ q) :
    (2 * p + 1) * (q + 1) ≤ 2 * (p + 1) * (q - 1) := by
  have he : 2 * (p + 1) * (q - 1) - (2 * p + 1) * (q + 1) =
      q - 4 * p - 3 := by ring
  omega

/-- Improved envelope when the later path begins at a prime that
supplies three and its next multiplier is at least four. -/
theorem opposedFrontierThreeGap (p q : ℤ) (hq : 2 * p + 1 ≤ q) :
    2 * (4 * p + 1) * (q + 1) ≤ 4 * (p + 1) * (2 * q - 1) := by
  have he : 4 * (p + 1) * (2 * q - 1) -
      2 * (4 * p + 1) * (q + 1) = 6 * (q - 2 * p - 1) := by ring
  omega

/-- A positive path-product excess that exceeds the exact source
correction requires a nonzero opposing contribution. -/
theorem opposedFrontierCancellation (P N d eta : ℚ)
    (hp : 1 + d ≤ P) (hr : P ≤ (1 + eta) * N) :
    d - eta ≤ (1 + eta) * (N - 1) := by
  calc
    d - eta ≤ P - 1 - eta := by linarith only [hp]
    _ ≤ (1 + eta) * N - 1 - eta := by linarith only [hr]
    _ = (1 + eta) * (N - 1) := by ring

theorem opposedFrontierCofactorThree (p E : ℤ)
    (hE : 8 ≤ E) (hp : 3 * p ≤ E + 1) : 8 * p ≤ 3 * E := by
  omega

theorem opposedFrontierCofactorFive (p E : ℤ)
    (hE : 11 ≤ E) (hp : 5 * p ≤ E + 1) : 32 * p ≤ 7 * E := by
  omega

end ResearchVerification

#print axioms ResearchVerification.opposedFrontierWideGap
#print axioms ResearchVerification.opposedFrontierThreeGap
#print axioms ResearchVerification.opposedFrontierCancellation
#print axioms ResearchVerification.opposedFrontierCofactorThree
#print axioms ResearchVerification.opposedFrontierCofactorFive
