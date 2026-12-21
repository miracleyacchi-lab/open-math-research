import Target

namespace RectangularH3.Backwards107
open scoped Nat

/-- Exactly the same-rank interval accessible by projection from the
unproved D8 right endpoint. This is arithmetic, not an exclusion. -/
theorem case3a_d8_rank_iff_1139 (c : ℕ) :
    expected 13 38 c = 437 ↔ 369 ≤ c ∧ c ≤ 375 := by
  let d := 51+c-2
  have hd : 0 < d := by dsimp [d]; omega
  have h1 : expected 13 38 c ≤ 436 ↔ 494*c ≤ d*436 := by
    change 494*c ⌈/⌉ d ≤ 436 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  have h2 : expected 13 38 c ≤ 437 ↔ 494*c ≤ d*437 := by
    change 494*c ⌈/⌉ d ≤ 437 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  dsimp [d] at h1 h2
  omega

#print axioms case3a_d8_rank_iff_1139
end RectangularH3.Backwards107
