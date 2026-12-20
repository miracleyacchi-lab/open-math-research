import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RectangularH3.SharedSpine

/-- Clearing the positive denominator in SHARED_SPINE §2 (4), without changing the
strict sign. The caller must supply the geometric inequality on the same record. -/
theorem charge_clear_denominator {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [MulRightStrictMono K] (alpha u k : K) (ha : 0 < alpha) :
    k * u < (1 + u) * (1 / alpha + u) ↔
      alpha * (k * u) < (1 + u) * (1 + alpha * u) := by
  have h : alpha * ((1 + u) * (1 / alpha + u)) =
      (1 + u) * (1 + alpha * u) := by
    field_simp
    <;> ring
  rw [← h]
  exact (mul_lt_mul_left ha).symm

end RectangularH3.SharedSpine

#print axioms RectangularH3.SharedSpine.charge_clear_denominator
