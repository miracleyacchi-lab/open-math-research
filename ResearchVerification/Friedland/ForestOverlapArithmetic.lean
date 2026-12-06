import Mathlib

namespace ResearchVerification.Friedland

/-- Signed excess e is positive for overlap, negative for a complement. -/
theorem forest_overlap_perfect_budget (m q B C k e : ℤ)
    (he : e = k * q - m)
    (hp : q * C = m * (m + q + B - 2)) :
    q * (C - (k + 1) * m) = m * (B - 2 - e) := by
  rw [he]
  calc
    _ = q * C - q * ((k + 1) * m) := by ring
    _ = _ := by rw [hp]; ring

/-- An overlap count of e edges leaves k-e component conditions. -/
theorem forest_overlap_slot_budget (m B k e : ℤ) :
    (k - e) * m + (B - k - 2) * m = (B - 2 - e) * m := by ring

/-- A single matched receiver cannot remove excess unmatched variables if e>=k. -/
theorem forest_overlap_unmatched_obstruction (m Q k e : ℤ)
    (he : Q = m + e) (h : k ≤ e) :
    1 ≤ (Q - k) - (m - 1) := by omega

/-- The common complement constraints cannot count more than the number of source labels. -/
theorem forest_complement_common_cap (tau m d : ℤ) (ht : 0 ≤ tau) :
    tau * min m d ≤ tau * m :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) ht

end ResearchVerification.Friedland
