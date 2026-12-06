import Mathlib

namespace ResearchVerification
namespace Erdos1052

/-- A positive quotient of a proper bounded remainder bounds the run modulus. -/
theorem transition_run_modulus_lt (c t q s : ℕ)
    (htc : t < c) (hs : 1 ≤ s) (h : t = q * s) : q < c := by
  calc
    q = q * 1 := by simp
    _ ≤ q * s := Nat.mul_le_mul_left q hs
    _ = t := h.symm
    _ < c := htc

/-- Complementary remainder identity for a run of ones. -/
theorem transition_one_run_complement (c t u q : ℤ)
    (h : t + c * (q - 1) = q * u) : q * (c - u) = c - t := by
  linear_combination h

end Erdos1052
end ResearchVerification

#print axioms ResearchVerification.Erdos1052.transition_run_modulus_lt
#print axioms ResearchVerification.Erdos1052.transition_one_run_complement
