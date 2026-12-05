import Mathlib

namespace ResearchVerification

/-- A one-sided integer approximation with a sub-unit scaled error gives the
    degree comparison needed by the reciprocal resultant argument. -/
theorem jointChargeElimination_degreeGap {n q H J D r s : ℕ}
    (h₁ : n * J ≤ q * H + r) (h₂ : q * H ≤ n * D + s)
    (herr : r + s < n) : J ≤ D := by
  by_contra hnot
  have hle : D + 1 ≤ J := by omega
  have hm := Nat.mul_le_mul_left n hle
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

#print axioms jointChargeElimination_degreeGap

end ResearchVerification
