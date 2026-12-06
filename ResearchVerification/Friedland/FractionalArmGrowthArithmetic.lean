import Mathlib

namespace ResearchVerification

/-- Growing the arm budget by m and the conormal dimension by k preserves balance. -/
theorem fractionalArmGrowthBudget (m k d S B : ℕ) :
    m * (d + k * B) ≤ k * (S + m * B) ↔ m * d ≤ k * S := by
  simp only [Nat.mul_add]
  have h : m * (k * B) = k * (m * B) := by ac_rfl
  rw [h]
  omega

/-- The number of new arms has a bounded remainder for each fixed ratio. -/
theorem fractionalArmGrowthRemainder (A m : ℕ) (hm : 0 < m) :
    A = m * (A / m) + A % m ∧ A % m < m := by
  constructor
  · have h := Nat.mod_add_div A m
    omega
  · exact Nat.mod_lt A hm

/-- (3,2) blocks together with singleton (1,1) blocks. -/
theorem fractionalArmThreeTwoPartition (n t : ℕ) (h : t ≤ n)
    (hb : 2 * n ≤ 3 * t) :
    2 * (n - t) ≤ t ∧
    n = 3 * (n - t) + (t - 2 * (n - t)) ∧
    t = 2 * (n - t) + (t - 2 * (n - t)) := by
  omega

end ResearchVerification
