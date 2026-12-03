import Mathlib

namespace ResearchVerification

/-- The complementary rectangular kernel has the same signed dimension defect. -/
theorem rectangularDualDimension (t h s q : ℤ) :
    t * (s - q) - s - s * (t - 1 - h) = h * s - t * q := by
  ring

/-- Balanced integer group sizes preserve the signed dimension total. -/
theorem rectangularBalancedTotal (t d r m k : ℤ) :
    (r - k) * (t - d * m) + k * (t - d * (m + 1)) =
      r * t - d * (r * m + k) := by
  ring

/-- No positive-part loss occurs when both groups have nonnegative residuals. -/
theorem rectangularPositivePartNonneg (u v A B : ℤ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * max 0 u + B * max 0 v = max 0 (A * u + B * v) := by
  have H : 0 ≤ A * u + B * v := add_nonneg (mul_nonneg hA hu) (mul_nonneg hB hv)
  simp only [max_eq_right hu, max_eq_right hv, max_eq_right H]

/-- The same identity holds when both groups have nonpositive residuals. -/
theorem rectangularPositivePartNonpos (u v A B : ℤ)
    (hu : u ≤ 0) (hv : v ≤ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * max 0 u + B * max 0 v = max 0 (A * u + B * v) := by
  have H : A * u + B * v ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA hu)
    (mul_nonpos_of_nonneg_of_nonpos hB hv)
  simp [max_eq_left hu, max_eq_left hv, max_eq_left H]

/-- Exact quadratic coefficient after eliminating the distinguished target coordinate. -/
theorem rectangularPerturbCoefficient {K : Type*} [CommRing K]
    (a b c d e eps : K) :
    (a + eps * b) - (c + eps * d) * (eps * e) =
      a + eps * (b - c * e) - eps^2 * d * e := by
  ring

end ResearchVerification

#print axioms ResearchVerification.rectangularDualDimension
#print axioms ResearchVerification.rectangularBalancedTotal
#print axioms ResearchVerification.rectangularPositivePartNonneg
#print axioms ResearchVerification.rectangularPositivePartNonpos
#print axioms ResearchVerification.rectangularPerturbCoefficient
