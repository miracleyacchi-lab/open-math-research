import Mathlib

namespace ResearchVerification

/-- Signed rounding errors in the shared exponent scale. -/
theorem simultaneousCompressionRounding (n q H r h j : ℤ)
    (hn : n = q*H+r) : q*(h-j*H) = q*h-n*j+j*r := by
  rw [hn]
  ring

/-- Aggregate height estimate after bounding the two residual terms. -/
theorem simultaneousCompressionBudget (n t cost x y z : ℝ)
    (hc : cost ≤ x+y+z) (hx : 32*(t*x) ≤ n)
    (hy : 32*(t*y) ≤ n) (hz : 32*(t*z) ≤ n) (ht : 0 ≤ t) :
    32*(t*cost) ≤ 3*n := by
  have hm := mul_le_mul_of_nonneg_left hc ht
  have he : t*(x+y+z) = t*x+t*y+t*z := by ring
  rw [he] at hm
  linarith only [hm, hx, hy, hz]

/-- The scaled mass estimates are incompatible. -/
theorem simultaneousCompressionMassContradiction (n t mass cost qsq : ℝ)
    (hn : 0 < n) (ht : 0 ≤ t) (hlow : n ≤ t*mass)
    (hup : mass ≤ cost+qsq) (hc : 32*(t*cost) ≤ 3*n)
    (hq : 64*(t*qsq) ≤ n) : False := by
  have hm := mul_le_mul_of_nonneg_left hup ht
  rw [mul_add] at hm
  linarith only [hm, hlow, hc, hq, hn]

#print axioms ResearchVerification.simultaneousCompressionRounding
#print axioms ResearchVerification.simultaneousCompressionBudget
#print axioms ResearchVerification.simultaneousCompressionMassContradiction

end ResearchVerification
