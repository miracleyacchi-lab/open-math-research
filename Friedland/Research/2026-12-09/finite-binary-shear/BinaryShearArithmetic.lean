import Mathlib

namespace ResearchVerification

theorem binaryShearScalar (l : ℚ) :
    ((1 + l) / 2)^2 - ((1 - l) / 2)^2 = l := by ring

theorem binaryReserveScaled (a m e : ℚ) (hm : a ≤ m) (hm0 : 0 ≤ m)
    (he : 0 ≤ e) (h : 24 * e ≤ a * (a - 16)) :
    12 * e * (a + m - 3) ≤ a * (a - 16) * m := by
  have h1 : a + m - 3 ≤ 2 * m := by linarith
  have h2 : 0 ≤ 12 * e := by positivity
  calc
    12 * e * (a + m - 3) ≤ 12 * e * (2 * m) :=
      mul_le_mul_of_nonneg_left h1 h2
    _ = (24 * e) * m := by ring
    _ ≤ (a * (a - 16)) * m := mul_le_mul_of_nonneg_right h hm0

theorem binaryHalfBudgetIdentity (a m e : ℚ) (ha : a ≠ 0)
    (hd : a + 2*m - 2 ≠ 0) :
    (a*m^2/(2*(a+2*m-2))-1/2-e) +
      (m-3)*(m^2/(2*(a+2*m-2))-1-e/a)-m^2/4 =
      (a-4)*m^2/(4*(a+2*m-2))-m+5/2-e*(1+(m-3)/a) := by
  field_simp [ha, hd] <;> ring

#print axioms binaryShearScalar
#print axioms binaryReserveScaled
#print axioms binaryHalfBudgetIdentity

end ResearchVerification
