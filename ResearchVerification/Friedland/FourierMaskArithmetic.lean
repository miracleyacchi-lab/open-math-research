import Mathlib

namespace ResearchVerification.Friedland.FourierMaskArithmetic

/-- The balanced difference-edge budget is controlled by the scalar remainder. -/
theorem windowBudget (k w q : ℤ) :
    w * (k * (k - 1) - q) =
      2 * k * (k - 1) + (k * (k - 1) * (w - 2) - w * q) := by
  ring

/-- At width k-1, retaining three cells per diagonal is exact. -/
theorem nearDiagonalBudget (k : ℤ) :
    (k - 1) * (k * k - 3 * k) = k * (k - 1) * (k - 3) := by
  ring

/-- The sum of labels of the even cyclic group cannot be divisible by its order. -/
theorem evenLabelImpossible (m z : ℤ) (hm : 0 < m) :
    m * (2 * m - 1) ≠ (2 * m) * z := by
  intro h
  have hzero : m * (2 * m - 1 - 2 * z) = 0 := by
    nlinarith [h]
  rcases mul_eq_zero.mp hzero with hz | hz
  · omega
  · omega

end ResearchVerification.Friedland.FourierMaskArithmetic
