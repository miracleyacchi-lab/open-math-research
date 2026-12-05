import Mathlib

namespace ResearchVerification

/-- Integer form of the half-uniform bound for an offset list. -/
theorem missingPrimePacking_half_mass (d k r : ℕ) (hk : 1 ≤ k) (hr : r < d) :
    k * d + r + 1 ≤ 2 * (k * d) := by
  have hd : d ≤ k * d := by
    simpa using Nat.mul_le_mul_right d hk
  omega

/-- The power inequality underlying the all-present-primes case. -/
theorem missingPrimePacking_self_power (t C v n : ℕ)
    (h : t ≤ C * v) (hv : v ^ n ≤ t) : t ^ n ≤ C ^ n * t := by
  calc
    t ^ n ≤ (C * v) ^ n := by gcongr
    _ = C ^ n * v ^ n := by rw [mul_pow]
    _ ≤ C ^ n * t := Nat.mul_le_mul_left _ hv

end ResearchVerification
