import Mathlib

namespace ResearchVerification

/-- The sum of two nonnegative reduced numerators on disjoint denominators
    dominates the complementary denominator times a charge lower bound. -/
theorem globalDerivative_cross_charge (N N2 N5 D2 D5 w : ℕ)
    (heq : N = N2 * D5 + N5 * D2) (hw : w ≤ N5) : w * D2 ≤ N := by
  calc
    w * D2 ≤ N5 * D2 := Nat.mul_le_mul_right D2 hw
    _ ≤ N2 * D5 + N5 * D2 := Nat.le_add_left _ _
    _ = N := heq.symm

/-- Arithmetic endpoint of the mixed-excess numerator bound. -/
theorem globalDerivative_height_bound (a b D M : ℕ)
    (horder : 4 * (a * b) ≤ D ^ 2) (hnum : D ^ 2 ≤ 2 * M) :
    2 * (a * b) ≤ M := by
  omega

/-- Squaring the ordinary-charge numerator preserves the exponent estimate. -/
theorem globalDerivative_five_bound (e c N M : ℕ)
    (hcharge : e ≤ N + c) (hsq : N ^ 2 ≤ M) : (e - c) ^ 2 ≤ M := by
  have h : e - c ≤ N := by omega
  calc
    (e - c) ^ 2 = (e - c) * (e - c) := pow_two _
    _ ≤ N * N := Nat.mul_le_mul h h
    _ = N ^ 2 := (pow_two _).symm
    _ ≤ M := hsq

#print axioms globalDerivative_cross_charge
#print axioms globalDerivative_height_bound
#print axioms globalDerivative_five_bound

end ResearchVerification
