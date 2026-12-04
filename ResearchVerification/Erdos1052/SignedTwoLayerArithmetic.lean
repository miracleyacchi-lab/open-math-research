import Mathlib

namespace ResearchVerification.Erdos1052

theorem signedTwoLayer_plus_square_gap (t c z : ℤ)
    (ht : 2 ≤ t) (hc : 1 ≤ c) (hct : c < t) (hz : 0 ≤ z) :
    t^2 + t + c ≠ z^2 := by
  intro he
  by_cases h : z ≤ t
  · have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t + z by omega)
    nlinarith
  · have h' : t + 1 ≤ z := by omega
    have hh := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ z + (t + 1) by omega)
    nlinarith

theorem signedTwoLayer_minus_square_gap (t c z : ℤ)
    (ht : 2 ≤ t) (hc : 1 ≤ c) (hct : c < t) (hz : 0 ≤ z) :
    t^2 - t + c ≠ z^2 := by
  intro he
  by_cases h : t ≤ z
  · have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z + t by omega)
    nlinarith
  · have h' : z ≤ t - 1 := by omega
    have hh := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (t - 1) + z by omega)
    nlinarith

theorem signedTwoLayer_mod16_residue (r s : ℕ)
    (hr : r = 1 ∨ r = 5 ∨ r = 9 ∨ r = 13)
    (hs : s % 8 = r % 8)
    (h : (1 + r) % 16 = (2 * s) % 16) : r = 1 := by
  omega

#print axioms signedTwoLayer_plus_square_gap
#print axioms signedTwoLayer_minus_square_gap
#print axioms signedTwoLayer_mod16_residue

end ResearchVerification.Erdos1052
