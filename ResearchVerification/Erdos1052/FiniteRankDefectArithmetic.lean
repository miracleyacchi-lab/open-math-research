import Mathlib

namespace ResearchVerification.Erdos1052.FiniteRankDefectArithmetic

/-- Three nonzero positive-axis support vectors cannot sum into the unit square. -/
theorem three_support_vectors_impossible
    (a b c d e f : ℕ)
    (ha : 0 < a + b) (hc : 0 < c + d) (he : 0 < e + f)
    (hx : a + c + e ≤ 1) (hy : b + d + f ≤ 1) : False := by
  omega

/-- A sum of two nonzero vectors in the unit square has the two distinct axes. -/
theorem two_support_vectors_axes
    (a b c d : ℕ)
    (ha : 0 < a + b) (hc : 0 < c + d)
    (hx : a + c ≤ 1) (hy : b + d ≤ 1) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
    (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) := by
  omega

/-- Negative coefficient binomial has a positive real zero in its monomial coordinate. -/
theorem negative_binomial_positive_zero (c : ℝ) (hc : c < 0) :
    ∃ t : ℝ, 0 < t ∧ 1 + c * t = 0 := by
  have hn : c ≠ 0 := ne_of_lt hc
  refine ⟨-1 / c, div_pos_of_neg_of_neg (by norm_num) hc, ?_⟩
  field_simp [hn] <;> ring

#print axioms three_support_vectors_impossible
#print axioms two_support_vectors_axes
#print axioms negative_binomial_positive_zero

end ResearchVerification.Erdos1052.FiniteRankDefectArithmetic
