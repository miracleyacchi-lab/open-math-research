import Mathlib

namespace ResearchVerification

/-- Algebraic form of a constant-multiplier affine run. Auxiliary candidate only. -/
theorem derivedEvent_affineClosed (m : ℤ) (p : ℕ → ℤ)
    (h : ∀ i, p (i + 1) = m * p i - 1) (n : ℕ) :
    (m - 1) * p n - 1 = m ^ n * ((m - 1) * p 0 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (m - 1) * p (n + 1) - 1 = m * ((m - 1) * p n - 1) := by
        rw [h n]
        ring
      _ = m ^ (n + 1) * ((m - 1) * p 0 - 1) := by
        rw [ih, pow_succ]
        ring

#print axioms derivedEvent_affineClosed
end ResearchVerification
