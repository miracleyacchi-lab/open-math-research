import Mathlib

namespace ResearchVerification

/-- A cyclic balanced window has one of two adjacent integer loads:
    the Euclidean remainders differ by less than one modulus. -/
theorem fourier_window_quotient (p k r t v d : ℤ)
    (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r < p)
    (ht0 : 0 ≤ t) (ht1 : t < p) (hv0 : 0 ≤ v) (hv1 : v < p)
    (h : p * d = p * k + r + t - v) : d = k ∨ d = k + 1 := by
  have hlow : -p < p * (d - k) := by nlinarith only [h, hr0, ht0, hv1]
  have hhigh : p * (d - k) < 2 * p := by nlinarith only [h, hr1, ht1, hv0]
  by_cases hd : d < k
  · have hmul := mul_le_mul_of_nonneg_left (show d - k ≤ -1 by omega) hp.le
    nlinarith only [hlow, hmul]
  · by_cases hu : k + 1 < d
    · have hmul := mul_le_mul_of_nonneg_left (show 2 ≤ d - k by omega) hp.le
      nlinarith only [hhigh, hmul]
    · omega

end ResearchVerification
