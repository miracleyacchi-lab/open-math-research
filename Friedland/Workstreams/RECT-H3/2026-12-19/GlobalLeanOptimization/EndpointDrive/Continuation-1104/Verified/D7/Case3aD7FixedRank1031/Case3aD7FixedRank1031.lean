import Case3aD7AllColours1031
import Case3aLowRoute

namespace RectangularH3.Backwards107
open scoped Nat

def case3aD7FixedRankHit1031 (a b c : ℕ) : Prop :=
  a = 13 ∧ b = 36 ∧ c ≤ 360 ∧ expected a b c = 414

theorem valid_case3a_d7_fixed_rank_1031 :
    ∀ {a b c : ℕ}, Strict a b c → case3aD7FixedRankHit1031 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c _ h
  rcases h with ⟨rfl,rfl,hc,hr⟩
  exact case3a_from_fixed_rank_endpoint hc hr Case3aD7.grid_13_36_360_1031

theorem case3a_d7_rank_iff_1031 (c : ℕ) :
    expected 13 36 c = 414 ↔ 353 ≤ c ∧ c ≤ 360 := by
  let d := 49+c-2
  have hd : 0 < d := by dsimp [d]; omega
  have h1 : expected 13 36 c ≤ 413 ↔ 468*c ≤ d*413 := by
    change 468*c ⌈/⌉ d ≤ 413 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  have h2 : expected 13 36 c ≤ 414 ↔ 468*c ≤ d*414 := by
    change 468*c ⌈/⌉ d ≤ 414 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  dsimp [d] at h1 h2
  omega

theorem case3a_d7_grid_353_through_360_1031 {c : ℕ} (hl : 353 ≤ c) (hu : c ≤ 360) :
    GridSpan 13 36 c (expected 13 36 c) :=
  case3a_from_fixed_rank_endpoint hu ((case3a_d7_rank_iff_1031 c).mpr ⟨hl,hu⟩)
    Case3aD7.grid_13_36_360_1031

#print axioms valid_case3a_d7_fixed_rank_1031
#print axioms case3a_d7_rank_iff_1031
#print axioms case3a_d7_grid_353_through_360_1031
end RectangularH3.Backwards107
