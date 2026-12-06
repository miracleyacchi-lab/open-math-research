import Mathlib

namespace ResearchVerification.Friedland

-- Scalar identities used in the high-density mixed row-jet cut proof.
theorem high_density_cut_budget (L s A a e b : ℤ) :
    (L * A - (A - e * b)) - ((s - 1) * A + e * b - (L - s) * (a + e)) =
      (L - s) * (A + a + e) := by ring

theorem high_density_cut_endpoint (L s A V B : ℤ)
    (hs : 0 ≤ s) (hA : A ≤ V - 1) :
    (L - s) * (V - 1 + 1) - L * (V - 1 + B - V) ≤
      (L - s) * (A + 1) - L * (A + B - V) := by
  have h := mul_nonneg hs (show 0 ≤ V - 1 - A by linarith)
  nlinarith only [h]

theorem high_density_three_slice_cut (L v : ℤ)
    (hL : 6 ≤ L) (hv : L ≤ v) :
    0 ≤ (2 * L - 9) * v - L ^ 2 + 18 := by
  have h₁ := mul_nonneg (show 0 ≤ 2 * L - 9 by linarith) (show 0 ≤ v - L by linarith)
  have h₂ := mul_nonneg (show 0 ≤ L - 3 by linarith) (show 0 ≤ L - 6 by linarith)
  nlinarith only [h₁, h₂]

end ResearchVerification.Friedland

#print axioms ResearchVerification.Friedland.high_density_cut_budget
#print axioms ResearchVerification.Friedland.high_density_cut_endpoint
#print axioms ResearchVerification.Friedland.high_density_three_slice_cut
