import Mathlib

namespace ResearchVerification.Friedland

/-- The anchor layer leaves enough exterior arms for the remaining layers. -/
theorem conormalArmPackingBudget (k d L : ℕ) (hd : 1 ≤ d)
    (h : k * (d + 1) ≤ k + k + L) : k * (d - 1) ≤ L := by
  have hd' : d + 1 = (d - 1) + 1 + 1 := by omega
  rw [hd'] at h
  simp only [Nat.mul_add, Nat.mul_one] at h
  omega

/-- Three anchor points supply two layers before exterior arms are needed. -/
theorem conormalTripleArmBudget (d L : ℕ) (h : 2 * d ≤ 4 + L) :
    2 * (d - 2) ≤ L := by
  omega

end ResearchVerification.Friedland
