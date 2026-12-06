import Mathlib

namespace ResearchVerification

/-- A pair uses one mark and one additional row. Its total rank budget cannot exceed the row count. -/
theorem pairedRemainder_budget (n t p d A w : ℕ) (h : t + p ≤ n) :
    t * min d A + p * min d w ≤ n * d := by
  calc
    t * min d A + p * min d w ≤ t * d + p * d :=
      Nat.add_le_add (Nat.mul_le_mul_left t (min_le_left _ _))
        (Nat.mul_le_mul_left p (min_le_left _ _))
    _ = (t + p) * d := by rw [Nat.add_mul]
    _ ≤ n * d := Nat.mul_le_mul_right d h

/-- Adding the pair budget improves the previous one-hot cap. -/
theorem pairedRemainder_cap_le (n t p d A w : ℕ) :
    n * d - (t * min d A + p * min d w) ≤ n * d - t * min d A := by
  omega

/-- If the individual and paired capacities both cover each row and all rows are assigned, the cap vanishes. -/
theorem pairedRemainder_cap_zero (n t p d A w : ℕ) (h : t + p = n)
    (hA : d ≤ A) (hw : d ≤ w) :
    n * d - (t * min d A + p * min d w) = 0 := by
  rw [min_eq_left hA, min_eq_left hw, ← Nat.add_mul, h, Nat.sub_self]

end ResearchVerification
