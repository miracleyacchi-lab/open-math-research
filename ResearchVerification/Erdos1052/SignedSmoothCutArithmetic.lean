import Mathlib

namespace ResearchVerification

/-- The integer marker excludes a unit product after the dyadic cut. -/
theorem signedSmooth_marker_no_unit (j r : ℤ)
    (h : (6 * j - 1) * r = 1) (hm : (6 * j - 1) % 4 = 1) : False := by
  have hp : 6 * j - 1 ≤ -2 ∨ 2 ≤ 6 * j - 1 := by omega
  have hr : r ≤ -1 ∨ 1 ≤ r := by
    by_contra hn
    have hz : r = 0 := by omega
    simp [hz] at h
  rcases hp with hp | hp <;> rcases hr with hr | hr
  · nlinarith [mul_nonneg (show 0 ≤ -(6 * j - 1) - 2 by omega)
      (show 0 ≤ -r - 1 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ -(6 * j - 1) by omega)
      (show 0 ≤ r by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ 6 * j - 1 by omega)
      (show 0 ≤ -r by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ 6 * j - 1 - 2 by omega)
      (show 0 ≤ r - 1 by omega)]

/-- An integer multiple strictly between minus its modulus and its modulus is zero. -/
theorem signedSmooth_small_multiple (z m k : ℤ)
    (hm : 0 < m) (h : z = m * k) (hlo : -m < z) (hhi : z < m) : z = 0 := by
  by_cases hk : k = 0
  · simp [h, hk]
  · have hs : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hs with hs | hs
    · nlinarith [mul_nonneg (le_of_lt hm) (show 0 ≤ -k - 1 by omega)]
    · nlinarith [mul_nonneg (le_of_lt hm) (show 0 ≤ k - 1 by omega)]

/-- Exact polynomial expansion of the high-input remainder. -/
theorem signedSmooth_cut_remainder (j r u v m : ℤ) :
    (6 * (j + m*u) - 1) * (r + m*v) - (6*j-1)*r =
      m * ((6*j-1)*v + 6*u*r + 6*m*u*v) := by ring

#print axioms signedSmooth_marker_no_unit
#print axioms signedSmooth_small_multiple
#print axioms signedSmooth_cut_remainder

end ResearchVerification
