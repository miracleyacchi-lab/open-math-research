import Mathlib

namespace ResearchVerification.Erdos1052

-- Arithmetic helpers only, not a formalization of the forest or H2 theorem.
theorem twoRootRecurrence (aPrev aNext a h : ℕ)
    (hh : aPrev < h) (hd : 2 * a + h ≤ aNext) :
    2 * a + aPrev < aNext := by omega

theorem noSmallPositiveDivisible (m n : ℕ) (hn : 0 < n)
    (hlt : n < m) (hdiv : m ∣ n) : False := by
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn hdiv)

theorem splitProduct (A B P Q T D : ℤ) :
    (A * P + T) * (B * Q - D) - A * B * P * Q =
      B * Q * T - A * P * D - T * D := by ring

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.twoRootRecurrence
#print axioms ResearchVerification.Erdos1052.noSmallPositiveDivisible
#print axioms ResearchVerification.Erdos1052.splitProduct
