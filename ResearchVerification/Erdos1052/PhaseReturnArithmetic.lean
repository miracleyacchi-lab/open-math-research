import Mathlib

namespace ResearchVerification.Erdos1052

/-- Arithmetic of an exactly aligned rational binary period. -/
theorem phaseReturnIdentity (b a s m c : ℤ)
    (hc : b * c = (m - 1) * (b * s - a)) :
    b * (m * s - c) = m * a + (b * s - a) := by
  calc
    b * (m * s - c) = m * (b * s) - b * c := by ring
    _ = m * a + (b * s - a) := by rw [hc]; ring

/-- If a period multiplier is 1 modulo q, iterating it is translation modulo q. -/
theorem phaseReturnTranslation (q m c : ℤ) (x : ℕ → ℤ)
    (hm : q ∣ m - 1) (hx : ∀ i : ℕ, x (i + 1) = m * x i - c)
    (j : ℕ) : q ∣ x j - x 0 + (j : ℤ) * c := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨u, hu⟩ := hm
    obtain ⟨v, hv⟩ := ih
    refine ⟨v + u * x j, ?_⟩
    calc
      x (j + 1) - x 0 + ((j + 1 : ℕ) : ℤ) * c =
          (x j - x 0 + (j : ℤ) * c) + (m - 1) * x j := by
        rw [hx j, Nat.cast_add, Nat.cast_one]
        ring
      _ = q * (v + u * x j) := by rw [hv, hu]; ring

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.phaseReturnIdentity
#print axioms ResearchVerification.Erdos1052.phaseReturnTranslation
