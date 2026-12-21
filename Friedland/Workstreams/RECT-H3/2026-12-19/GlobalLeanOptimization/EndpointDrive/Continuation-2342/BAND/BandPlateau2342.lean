import BandLowerGridComplete1920
import Case3aLowRoute

namespace RectangularH3.Backwards107

/-- Project the fixed BAND matrix at the rank-135 endpoint, with rank
verified separately at each of the four intervening third dimensions. -/
def fixedBandHit2342 (a b c : ℕ) : Prop :=
  a = 13 ∧ b = 13 ∧ 92 ≤ c ∧ c ≤ 95

theorem valid_fixed_band_2342 :
    ∀ {a b c : ℕ}, Strict a b c → fixedBandHit2342 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c _ h
  rcases h with ⟨rfl,rfl,hl,hu⟩
  have hr : expected 13 13 c = 135 := by
    have hc : c = 92 ∨ c = 93 ∨ c = 94 ∨ c = 95 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  exact case3a_from_fixed_rank_endpoint hu hr
    BandCoordinate1522.grid_13_13_95_lower1920

#print axioms valid_fixed_band_2342
end RectangularH3.Backwards107
