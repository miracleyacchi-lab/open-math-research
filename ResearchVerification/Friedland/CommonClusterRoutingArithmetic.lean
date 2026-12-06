import Mathlib

namespace ResearchVerification

/-- Each cluster uses one mark, plus extra rows, and cannot spend more than its row budget. -/
theorem commonCluster_gain_le (m d A q : ℕ) (hm : 1 ≤ m) :
    min d A + min ((m - 1) * d) (2 * q) ≤ m * d := by
  calc
    min d A + min ((m - 1) * d) (2 * q) ≤ d + (m - 1) * d :=
      Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
    _ = (1 + (m - 1)) * d := by rw [Nat.add_mul, one_mul]
    _ = m * d := by
      have hm' : 1 + (m - 1) = m := by omega
      rw [hm']

/-- Full common-cluster budget when both ordinary and difference slots suffice. -/
theorem commonCluster_gain_eq (m d A q : ℕ) (hm : 1 ≤ m)
    (hA : d ≤ A) (hq : (m - 1) * d ≤ 2 * q) :
    min d A + min ((m - 1) * d) (2 * q) = m * d := by
  rw [min_eq_left hA, min_eq_left hq]
  calc
    d + (m - 1) * d = (1 + (m - 1)) * d := by rw [Nat.add_mul, one_mul]
    _ = m * d := by
      have hm' : 1 + (m - 1) = m := by omega
      rw [hm']

end ResearchVerification
