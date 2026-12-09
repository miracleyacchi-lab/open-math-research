import Mathlib

namespace ResearchVerification

/-- Arithmetic obstruction to a perfect receiver group with a strictly smaller
per-added-coordinate capacity. Candidate only; not yet compiled. -/
theorem strict_receiver_growth_budget (q k L0 S d n0 g : ℕ)
    (hq : q < k) (hS : 0 < S)
    (hbase : n0 * d ≤ k * L0) (hgrowth : g * d ≤ q * S) :
    (n0 + g) * d < k * (L0 + S) := by
  have hcap : q * S < k * S := Nat.mul_lt_mul_of_pos_right hq hS
  rw [Nat.add_mul, Nat.mul_add]
  omega

#print axioms strict_receiver_growth_budget

end ResearchVerification
