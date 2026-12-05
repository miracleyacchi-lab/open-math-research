import Mathlib

namespace ResearchVerification.Friedland.PrefixCongruenceArithmetic

/-- Cancellation of the fixed background dimension from a deletion-prefix congruence. -/
theorem cancelBackground (m n d K s D : ℤ) :
    n ∣ (m * d + (K * n - m * s + D)) ↔ n ∣ (m * (s - d) - D) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨K - t, ?_⟩
    calc
      m * (s - d) - D = K * n - (m * d + (K * n - m * s + D)) := by ring
      _ = n * (K - t) := by rw [ht]; ring
  · rintro ⟨t, ht⟩
    refine ⟨K - t, ?_⟩
    calc
      m * d + (K * n - m * s + D) = K * n - (m * (s - d) - D) := by ring
      _ = n * (K - t) := by rw [ht]; ring

/-- Each positive strict transition increases the last increment by at least one. -/
theorem strictTransition (old next bound : ℕ) (h : old < next) (h' : next < bound) :
    old + 1 ≤ next ∧ next ≤ bound - 1 := by omega

end ResearchVerification.Friedland.PrefixCongruenceArithmetic
