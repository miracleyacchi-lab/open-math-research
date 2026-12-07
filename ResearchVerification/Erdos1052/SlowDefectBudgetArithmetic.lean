import Mathlib

namespace ResearchVerification.Erdos1052.SlowDefectBudgetArithmetic

/-- If every complete block has a lower charge, the other blocks reduce
    the maximum possible charge of any marked block. Arithmetic only. -/
theorem defect_budget {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (i : ι) (m M C : ℝ) (hi : i ∈ s)
    (hmin : ∀ j ∈ s, m - C ≤ f j)
    (htotal : ∑ j ∈ s, f j ≤ M + m) :
    f i - m ≤ M - ((s.card : ℝ) - 1) * (m - C) := by
  classical
  have hnonneg : ∀ j ∈ s, 0 ≤ f j - (m - C) := by
    intro j hj
    linarith [hmin j hj]
  have hle : f i - (m - C) ≤ ∑ j ∈ s, (f j - (m - C)) :=
    Finset.single_le_sum hnonneg hi
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hle
  nlinarith

/-- Multiplicative charge of a missing-root forest gives the matched
    target-denominator bound. Arithmetic interface only. -/
theorem matched_denominator_bound (x t q d v : ℝ)
    (ht : 0 < t) (hx : x ≤ t * q) (hq : q < 2 * d)
    (hd : t * d ≤ v) : x < 2 * v := by
  have h := mul_lt_mul_of_pos_left hq ht
  nlinarith

#print axioms defect_budget
#print axioms matched_denominator_bound

end ResearchVerification.Erdos1052.SlowDefectBudgetArithmetic
