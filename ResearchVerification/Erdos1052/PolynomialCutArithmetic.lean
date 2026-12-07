import Mathlib

namespace ResearchVerification.Erdos1052.PolynomialCutArithmetic

/-- Alternating odd-quotient polynomial, evaluated by a recurrence. -/
def oddPacket (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => x^2 * oddPacket x n - x + 1

/-- Elementary polynomial identity; not a formalization of the Subspace Theorem. -/
theorem oddPacket_identity (x : ℤ) (n : ℕ) :
    (x + 1) * oddPacket x n = x^(2*n+1) + 1 := by
  induction n with
  | zero => simp [oddPacket]
  | succ n ih =>
    have he : 2*(n+1)+1 = (2*n+1)+2 := by omega
    rw [oddPacket, he, pow_add]
    calc
      (x + 1) * (x^2 * oddPacket x n - x + 1) =
          x^2 * ((x+1) * oddPacket x n) - x^2 + 1 := by ring
      _ = x^(2*n+1) * x^2 + 1 := by rw [ih]; ring

/-- Every positive odd-base alternating packet is odd (in fact for any odd x). -/
theorem oddPacket_odd (x : ℤ) (n : ℕ) (hx : ∃ z : ℤ, x = 2*z+1) :
    ∃ z : ℤ, oddPacket x n = 2*z+1 := by
  obtain ⟨z, hz⟩ := hx
  induction n with
  | zero => exact ⟨0, by simp [oddPacket]⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(2*z+1)^2*w + 2*z^2+z, ?_⟩
    rw [oddPacket, hw, hz]
    ring

#print axioms oddPacket_identity
#print axioms oddPacket_odd

end ResearchVerification.Erdos1052.PolynomialCutArithmetic
