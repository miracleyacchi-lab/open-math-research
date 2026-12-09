import Mathlib

namespace ResearchVerification.Friedland.RectShared

/-- Arithmetic part only of the mixed diagonal border criterion. -/
def mixedBorderBudget (a b c k : ℕ) : ℕ :=
  max ((a-k)*(b-(k-1)))
    (max ((a-k)*(c-(k-1))) (((a-k)*(b+c-(k-1))+1)/2))

theorem ceilHalf_le_iff (n r : ℕ) : (n+1)/2 ≤ r ↔ n ≤ 2*r := by
  omega

theorem mixedBorderBudget_le_iff (a b c k r : ℕ) :
    mixedBorderBudget a b c k ≤ r ↔
      (a-k)*(b-(k-1)) ≤ r ∧ (a-k)*(c-(k-1)) ≤ r ∧
      (a-k)*(b+c-(k-1)) ≤ 2*r := by
  simp only [mixedBorderBudget, max_le_iff, ceilHalf_le_iff]

theorem threeSlice_twoMarks (b c r : ℕ) (h : b ≤ c) :
    mixedBorderBudget 3 b c 2 ≤ r ↔ c-1 ≤ r := by
  rw [mixedBorderBudget_le_iff]
  norm_num
  omega

theorem threeSlice_oneMark (b c r : ℕ) (h : b ≤ c) :
    mixedBorderBudget 3 b c 1 ≤ r ↔ 2*c ≤ r := by
  rw [mixedBorderBudget_le_iff]
  norm_num
  omega

end ResearchVerification.Friedland.RectShared
