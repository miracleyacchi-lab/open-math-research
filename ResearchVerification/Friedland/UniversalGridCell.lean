import Mathlib

namespace ResearchVerification

/-- Exact symmetric grid budget over the integers. -/
theorem universalGridCellBudget (a d k g : ℤ)
    (ha : a = 2 + k * d) (hg : 2 * g = 2 * d + k * (d ^ 2 - 1)) :
    a + 2 * d * g - 2 = a * d ^ 2 := by
  linear_combination d * hg + (1 - d ^ 2) * ha

/-- The asymmetric grid is also perfect. -/
theorem universalGridRectangleBudget (a d p q : ℤ)
    (h : a + d * (p + q) - 2 = a * d ^ 2) :
    p * q * (a + d * p + d * q - 2) = a * (d * p) * (d * q) := by
  linear_combination p * q * h

/-- Critical-boundary gap from the same local budget. -/
theorem universalGridCriticalGap (a d p q : ℤ)
    (h : a + d * (p + q) - 2 = a * d ^ 2) :
    (a - 1) * (d * p - 1) - d * q = a * (d * p - d ^ 2) - 1 := by
  linear_combination -h

/-- A single actual graph-line coefficient realizes the desired functional. -/
theorem universalGridLineRecovery {F : Type*} [Field F] {n : ℕ}
    (c v : Fin n → F) (j : Fin n) (w : F)
    (hc : c j ≠ 0) (hj : v j = w / c j)
    (hz : ∀ i, i ≠ j → v i = 0) :
    ∑ i, c i * v i = w := by
  classical
  calc
    (∑ i, c i * v i) = c j * v j := by
      apply Finset.sum_eq_single j
      · intro i _ hi
        rw [hz i hi, mul_zero]
      · simp
    _ = w := by
      rw [hj]
      field_simp

end ResearchVerification

#print axioms ResearchVerification.universalGridCellBudget
#print axioms ResearchVerification.universalGridRectangleBudget
#print axioms ResearchVerification.universalGridCriticalGap
#print axioms ResearchVerification.universalGridLineRecovery
