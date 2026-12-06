import Mathlib

namespace ResearchVerification.Erdos1052.PeriodicPathCompressionArithmetic

/-- The exact affine-word composition used to collapse repeated paths. -/
theorem affine_word_comp (a b c d x : ℤ) :
    c * (a * x - b) - d = (c * a) * x - (c * b + d) := by
  ring

/-- The cleared-denominator recurrence for appending one repeated word. -/
theorem repeat_step (A B T p q : ℤ)
    (h : (A - 1) * q = T * (A - 1) * p - B * (T - 1)) :
    (A - 1) * (A * q - B) =
      (A * T) * (A - 1) * p - B * (A * T - 1) := by
  linear_combination A * h

/-- A near-leading mixed term bounds the source deficit. -/
theorem deficit_from_mixed (n H S r u v C : ℤ)
    (hu : n + S - 2 * r ≤ u) (hv : v ≤ H + S)
    (hgap : u - v ≤ C) : n - H ≤ C + 2 * r := by
  omega

/-- Multiplying the denominator factors loses at most a factor two per factor. -/
theorem factor_half (A : ℤ) (hA : 2 ≤ A) : A ≤ 2 * (A - 1) := by
  omega

#print axioms affine_word_comp
#print axioms repeat_step
#print axioms deficit_from_mixed
#print axioms factor_half

end ResearchVerification.Erdos1052.PeriodicPathCompressionArithmetic
