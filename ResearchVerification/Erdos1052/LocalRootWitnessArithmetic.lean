import Mathlib

namespace ResearchVerification
namespace Erdos1052
namespace LocalRootWitnessArithmetic

/-- Elementary exponent selection used in the local-witness diagnostic. -/
theorem selected_exponent_mod_six (d t : ℕ)
    (hd : d % 6 = 1 ∨ d % 6 = 5) (ht : t % 6 = 5) :
    (if d % 6 = 1 then d else t * d) % 6 = 1 := by
  rcases hd with hd | hd
  · simp [hd]
  · have hn : d % 6 ≠ 1 := by omega
    simp only [hn, if_false]
    calc
      (t * d) % 6 = ((t % 6) * (d % 6)) % 6 := Nat.mul_mod t d 6
      _ = 1 := by rw [ht, hd]

/-- Literal small odd-exponent exclusions, not the complete H2 hypotheses. -/
theorem odd_source_literal_filters (a : ℕ) (h6 : a % 6 = 1)
    (h5 : a % 5 ≠ 0) (h7 : a % 7 ≠ 0) :
    a % 6 ≠ 3 ∧ a % 6 ≠ 5 ∧ a % 10 ≠ 5 ∧ a % 14 ≠ 7 := by
  omega

end LocalRootWitnessArithmetic
end Erdos1052
end ResearchVerification
