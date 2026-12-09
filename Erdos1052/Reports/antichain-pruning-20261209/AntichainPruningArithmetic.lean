import Mathlib

namespace ResearchVerification.Erdos1052

-- Arithmetic consequence only, not a formalization of the forest theorem.
theorem antichain_remainder_bound (r : ℕ) (R : ℕ → ℕ)
    (h : ∀ k < r, R k ≤ 2 * R (k + 1) + k + 4) :
    R 0 + 2 ≤ 2 ^ r * (R r + r + 2) := by
  have step : ∀ k < r, R k + k + 2 ≤ 2 * (R (k + 1) + (k + 1) + 2) := by
    intro k hk
    have hh := h k hk
    omega
  have chain : ∀ k ≤ r, R 0 + 2 ≤ 2 ^ k * (R k + k + 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hs := step k (by omega)
      calc
        R 0 + 2 ≤ 2 ^ k * (R k + k + 2) := hp
        _ ≤ 2 ^ k * (2 * (R (k + 1) + (k + 1) + 2)) := Nat.mul_le_mul_left _ hs
        _ = 2 ^ (k + 1) * (R (k + 1) + (k + 1) + 2) := by
          rw [pow_succ]
          ring
  exact chain r le_rfl

#print axioms antichain_remainder_bound

end ResearchVerification.Erdos1052
