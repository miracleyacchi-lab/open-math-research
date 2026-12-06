import Mathlib

namespace ResearchVerification.Erdos1052

/-- The common offset cancels from two frontier residual equations. -/
theorem frontier_residual_weighted_difference
    (p q x y u m : ℤ)
    (hx : p * x = p * u + m) (hy : q * y = q * u + m) :
    p * x - q * y = (p - q) * u := by
  rw [hx, hy]
  ring

/-- A common divisor of the two scaled residuals divides the weighted label difference. -/
theorem frontier_residual_common_dvd
    (p q x y u m d : ℤ)
    (hx : p * x = p * u + m) (hy : q * y = q * u + m)
    (hdx : d ∣ x) (hdy : d ∣ y) : d ∣ (p - q) * u := by
  rw [← frontier_residual_weighted_difference p q x y u m hx hy]
  obtain ⟨a, ha⟩ := hdx
  obtain ⟨b, hb⟩ := hdy
  refine ⟨p * a - q * b, ?_⟩
  rw [ha, hb]
  ring

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.frontier_residual_weighted_difference
#print axioms ResearchVerification.Erdos1052.frontier_residual_common_dvd
