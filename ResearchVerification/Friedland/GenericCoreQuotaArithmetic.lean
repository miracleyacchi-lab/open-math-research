import Mathlib

namespace ResearchVerification

/-- The single-owner quota budget at perfect dimension count. -/
theorem genericCore_perfectBudget (s k A W h : ℤ)
    (hp : s * A = k * (W + h - 1)) :
    (s - k) * A + k * (A - (h - 1)) = k * W := by
  calc
    (s - k) * A + k * (A - (h - 1)) = s * A - k * (h - 1) := by ring
    _ = k * W := by rw [hp]; ring

/-- Exact width-two cycle quota identity, without a diagonal-mark hypothesis. -/
theorem genericCore_fourQuota (s k u v q : ℤ)
    (hp : s * (4 * u) = k * (4 * q + 4 * v)) :
    (s - k) * u + k * (u - v) = k * q := by
  have h : 4 * ((s - k) * u + k * (u - v) - k * q) = 0 := by
    calc
      4 * ((s - k) * u + k * (u - v) - k * q) =
          s * (4 * u) - k * (4 * q + 4 * v) := by ring
      _ = 0 := by rw [hp]; ring
  omega

#print axioms genericCore_perfectBudget
#print axioms genericCore_fourQuota

end ResearchVerification
