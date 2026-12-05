import Mathlib

namespace ResearchVerification

/-- Arithmetic kernel of the omitted-root bound. The nonzero integral
cross-multiplied difference supplies `1 ≤ d` in the application. -/
theorem nested_packet_omission_bound (m p c k d : ℚ)
    (hm : 1 ≤ m) (hc : 0 ≤ c) (hk : 0 ≤ k) (hd : 1 ≤ d)
    (hg : d * m ≤ k * p) (hr : p * c ≤ m + 1) : c ≤ 2 * k := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ≤ d * m := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hm0]
  have h2 : m * c ≤ k * (m + 1) := calc
    m * c ≤ (k * p) * c := mul_le_mul_of_nonneg_right (le_trans h1 hg) hc
    _ = k * (p * c) := by ring
    _ ≤ k * (m + 1) := mul_le_mul_of_nonneg_left hr hk
  have h3 : k * (m + 1) ≤ (2 * k) * m := by
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hm)]
  by_contra! hn
  have h4 : (2 * k) * m < c * m := mul_lt_mul_of_pos_right hn (by linarith)
  nlinarith [h2, h3, h4]

#print axioms nested_packet_omission_bound

end ResearchVerification
