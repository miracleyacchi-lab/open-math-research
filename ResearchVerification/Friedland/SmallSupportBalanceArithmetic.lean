import Mathlib

namespace ResearchVerification.Friedland

/-- Incidence counts each independent edge coordinate twice. -/
theorem smallSupportBalanceArithmetic (total spanDim kernelDim : ℕ)
    (hRank : total = spanDim + kernelDim) (hIncidence : 2 * kernelDim ≤ total) :
    total ≤ 2 * spanDim := by
  omega

/-- Equality forces both the kernel bound and the span bound to be sharp. -/
theorem smallSupportBalanceEquality (total spanDim kernelDim ambientDim : ℕ)
    (hRank : total = spanDim + kernelDim) (hIncidence : 2 * kernelDim ≤ total)
    (hSpan : spanDim ≤ ambientDim) (hEq : total = 2 * ambientDim) :
    spanDim = ambientDim ∧ kernelDim = ambientDim := by
  omega

/-- A positive common intersection dimension is impossible with too many labels. -/
theorem smallSupportNoSymmetricIntersection (r u ell : ℕ)
    (hLabels : 2 * u < r) (hBudget : r * ell ≤ 2 * u) : ell = 0 := by
  by_contra hne
  have hpos : 1 ≤ ell := by omega
  have hmul : r * 1 ≤ r * ell := Nat.mul_le_mul_left r hpos
  omega

end ResearchVerification.Friedland
