import Mathlib

namespace ResearchVerification.Erdos1052.HeterogeneousPrecision

/-- If two coprime integers both clear a reduced denominator, it is one.
    The application to coefficients requires the independent denominator arguments. -/
theorem denominator_eq_one (R q D : ℕ)
    (hcop : Nat.Coprime R q) (hR : D ∣ R) (hq : D ∣ q) : D = 1 := by
  have hg : Nat.gcd R q = 1 := hcop
  have hd : D ∣ Nat.gcd R q := Nat.dvd_gcd hR hq
  rw [hg] at hd
  exact Nat.dvd_one.mp hd

/-- Evaluation at one contradicts monic integral divisibility for d>1. -/
theorem no_integral_quotient (d R z : ℤ)
    (hd : 1 < d) (hR : 0 < R) (he : R = (d * R) * z) : False := by
  have hh : R * (d * z - 1) = 0 := by
    calc
      R * (d * z - 1) = (d * R) * z - R := by ring
      _ = R - R := by rw [← he]
      _ = 0 := sub_self R
  have hz : d * z - 1 = 0 := (mul_eq_zero.mp hh).resolve_left (ne_of_gt hR)
  have hdz : d * z = 1 := by linarith
  by_cases h : z ≤ 0
  · have hz0 : d * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) h
    linarith
  · have h1 : 1 ≤ z := by omega
    have hz1 : d * 1 ≤ d * z := mul_le_mul_of_nonneg_left h1 (by omega)
    linarith

/-- An interior abundance interval has positive distance from all integers. -/
theorem integer_gap (x δ : ℝ) (z : ℤ)
    (hl : 1 + δ ≤ x) (hu : x ≤ 2 - δ) (hδ : 0 ≤ δ) :
    δ ≤ |x - (z : ℝ)| := by
  by_cases h : z ≤ 1
  · have hr : (z : ℝ) ≤ 1 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h2 : 2 ≤ z := by omega
    have hr : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h2
    rw [abs_of_nonpos (by linarith)]
    linarith

end ResearchVerification.Erdos1052.HeterogeneousPrecision

#print axioms ResearchVerification.Erdos1052.HeterogeneousPrecision.denominator_eq_one
#print axioms ResearchVerification.Erdos1052.HeterogeneousPrecision.no_integral_quotient
#print axioms ResearchVerification.Erdos1052.HeterogeneousPrecision.integer_gap
