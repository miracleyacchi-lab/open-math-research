import Mathlib

namespace ResearchVerification.Erdos1052.PrivateChargeGap

theorem rational_gap_of_num_den (A B : ℕ) (hB : 0 < B) (h : B < A) :
    (1 : ℚ) / B ≤ (A : ℚ) / B - 1 := by
  have hb : (0 : ℚ) < B := by exact_mod_cast hB
  have hab : (B : ℚ) + 1 ≤ A := by
    exact_mod_cast (show B + 1 ≤ A by omega)
  calc
    (1 : ℚ) / B ≤ ((A : ℚ) - B) / B :=
      div_le_div_of_nonneg_right (by linarith) hb.le
    _ = (A : ℚ) / B - 1 := by rw [sub_div, div_self (ne_of_gt hb)]

theorem quotient_gap (r x d : ℚ) (hd : 0 < d) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (hxd : x ≤ d / 2) (hr : 1 + d ≤ r) :
    d / 4 ≤ r / (1 + x) - 1 := by
  have hp : 0 < 1 + x := by linarith
  apply (le_sub_iff_add_le).2
  apply (le_div_iff₀ hp).2
  nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hx1)]

theorem small_factor_cannot_cross (r x d : ℚ) (hd : 0 < d) (hx : 0 ≤ x)
    (hxd : x ≤ d / 2) (hr : r ≤ 1 - d) : r * (1 + x) < 1 := by
  have hp : 0 ≤ 1 + x := by linarith
  have hm := mul_le_mul_of_nonneg_right hr hp
  nlinarith [mul_nonneg hd.le hx]

end ResearchVerification.Erdos1052.PrivateChargeGap

#print axioms ResearchVerification.Erdos1052.PrivateChargeGap.rational_gap_of_num_den
#print axioms ResearchVerification.Erdos1052.PrivateChargeGap.quotient_gap
#print axioms ResearchVerification.Erdos1052.PrivateChargeGap.small_factor_cannot_cross
