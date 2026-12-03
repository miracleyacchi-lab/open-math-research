import Mathlib

/- Elementary candidates, not kernel-checked in the current runtime. -/
namespace Erdos1052PeriodicQuotient

theorem divisor_after_exact_division (D r p A R : ℤ)
    (hD : D ≠ 0) (heq : D * p = A + R)
    (hdiv : D * r ∣ A + R) : r ∣ p := by
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ hD
  calc
    D * p = A + R := heq
    _ = D * r * k := hk
    _ = D * (r * k) := mul_assoc D r k

theorem unique_bounded_residue (D R S k : ℤ)
    (hD : 0 < D) (hR : 0 < R) (hRD : R < D)
    (hS : 0 < S) (hSD : S < D) (heq : R - S = D * k) : R = S := by
  by_cases hk : k = 0
  · rw [hk, mul_zero] at heq
    omega
  · by_cases hpos : 0 < k
    · have hmul : D * 1 ≤ D * k := mul_le_mul_of_nonneg_left (by omega) hD.le
      linarith
    · have hmul : D * k ≤ D * (-1) := mul_le_mul_of_nonneg_left (by omega) hD.le
      linarith

#print axioms divisor_after_exact_division
#print axioms unique_bounded_residue
end Erdos1052PeriodicQuotient
