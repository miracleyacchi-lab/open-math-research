import Mathlib

namespace ResearchVerification.Erdos1052.GcdLifting

/-- Arithmetic core of the exact cut recovery; coprimality must be established
    by the actual ordinary-prime supply argument, not assumed for H2. -/
theorem recover_row_multiplier (L p m c k : ℕ)
    (hL : L = m * c) (hp : p + 1 = m * k)
    (hc : Nat.Coprime c k) : Nat.gcd L (p + 1) = m := by
  have hg : Nat.gcd c k = 1 := hc
  rw [hL, hp, Nat.gcd_mul_left, hg, mul_one]

/-- The two-root sum is fixed by the exact source and cut values. -/
theorem two_root_gap (c p q Q L : ℤ)
    (hQ : Q = c * p * q) (hL : L = c * (p + 1) * (q + 1)) :
    L - Q = c * (p + q + 1) := by
  rw [hQ, hL]
  ring

end ResearchVerification.Erdos1052.GcdLifting
