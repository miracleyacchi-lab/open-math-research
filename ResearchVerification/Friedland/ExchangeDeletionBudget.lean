import Mathlib

namespace ResearchVerification.Friedland

/-- If every active block can be prescribed independently, the two lost
    directions per active block cannot be recovered at a perfect budget. -/
theorem exchange_support_deficit (j n delta rank : ℕ)
    (hn : 2 ≤ n) (hbudget : j * n ≤ delta)
    (hrank : rank ≤ j * (n - 2)) : rank + 2 * j ≤ delta := by
  have hsum : n - 2 + 2 = n := by omega
  calc
    rank + 2 * j ≤ j * (n - 2) + 2 * j := Nat.add_le_add_right hrank _
    _ = j * n := by
      calc
        j * (n - 2) + 2 * j = j * (n - 2 + 2) := by ring
        _ = j * n := by rw [hsum]
    _ ≤ delta := hbudget

end ResearchVerification.Friedland
