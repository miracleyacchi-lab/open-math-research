import Case3aLowRoute

namespace RectangularH3.Backwards107
open scoped Nat

theorem band_coordinate_rank_iff_1552 (c : ℕ) :
    expected 13 13 c = 135 ↔ 92 ≤ c ∧ c ≤ 95 := by
  let d := 26+c-2
  have hd : 0 < d := by dsimp [d]; omega
  have h1 : expected 13 13 c ≤ 134 ↔ 169*c ≤ d*134 := by
    change 169*c ⌈/⌉ d ≤ 134 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  have h2 : expected 13 13 c ≤ 135 ↔ 169*c ≤ d*135 := by
    change 169*c ⌈/⌉ d ≤ 135 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  dsimp [d] at h1 h2
  omega

theorem d8_coordinate_rank_iff_1552 (c : ℕ) :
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

#print axioms band_coordinate_rank_iff_1552
#print axioms d8_coordinate_rank_iff_1552
end RectangularH3.Backwards107
