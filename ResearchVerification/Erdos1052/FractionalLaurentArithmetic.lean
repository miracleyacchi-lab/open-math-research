import Mathlib

namespace ResearchVerification

/-- Final linear denominator budget (arithmetic consequence only). -/
theorem fractionalLaurentMassBudget (n mass t M B : ℝ)
    (hlo : n ≤ 2 * t * mass)
    (hhi : 4 * t * mass ≤ 4 * t * M * B + n) :
    n ≤ 4 * t * M * B := by
  nlinarith only [hlo, hhi]

/-- Local weighted anchor estimate, after the exact norm and rounding steps. -/
theorem fractionalLaurentAnchor (w m n q q0 H : ℝ)
    (hm : 0 ≤ m) (hH : 0 ≤ H)
    (hcost : w ≤ 4 * q * H)
    (hround : 2 * m * q ≤ 3 * n * q0) :
    m * w ≤ 6 * n * q0 * H := by
  have h1 := mul_le_mul_of_nonneg_left hcost hm
  have h2 := mul_le_mul_of_nonneg_right hround hH
  nlinarith only [h1, h2]

/-- The square cap follows using the number of positive sites at most H. -/
theorem fractionalLaurentSquare (w m n q0 H : ℝ)
    (hw : 0 ≤ w) (hH : 0 ≤ H)
    (hcount : w ≤ H * m)
    (hlocal : m * w ≤ 6 * n * q0 * H) :
    w^2 ≤ 6 * n * q0 * H^2 := by
  have h1 := mul_le_mul_of_nonneg_left hcount hw
  have h2 := mul_le_mul_of_nonneg_right hlocal hH
  nlinarith only [h1, h2]

/-- Exact negative control: the two polynomials in the actual local
binary example have a common quadratic factor. -/
theorem fractionalLaurentNegativeControl (z : ℤ) :
    16 - 2*z^2 - z^3 = -(z-2)*(z^2+4*z+8) ∧
    z^4+64 = (z^2-4*z+8)*(z^2+4*z+8) := by
  constructor <;> ring

end ResearchVerification

#print axioms ResearchVerification.fractionalLaurentMassBudget
#print axioms ResearchVerification.fractionalLaurentAnchor
#print axioms ResearchVerification.fractionalLaurentSquare
#print axioms ResearchVerification.fractionalLaurentNegativeControl
