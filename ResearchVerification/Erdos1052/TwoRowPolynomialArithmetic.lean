import Mathlib

namespace ResearchVerification.Erdos1052.TwoRowPolynomialArithmetic

/-- Discriminant identity for two unallocated forest row multipliers. -/
theorem two_row_discriminant (A B u v : ℤ) :
    (A*u+B*v)^2 - 4*A*B*(u*v) = (A*u-B*v)^2 := by
  ring

/-- A zero coefficient case reduces to rational linear recovery. -/
theorem single_coefficient_recovery (A u D : ℚ) (hA : A ≠ 0)
    (h : A*u = D) : u = D/A := by
  apply (eq_div_iff hA).2
  simpa [mul_comm] using h

#print axioms two_row_discriminant
#print axioms single_coefficient_recovery

end ResearchVerification.Erdos1052.TwoRowPolynomialArithmetic
