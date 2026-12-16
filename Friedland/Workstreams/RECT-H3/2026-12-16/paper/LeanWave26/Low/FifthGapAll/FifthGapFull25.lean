import FifthGapAlmost25
import GF3Data4_17_24
import GF3Data4_18_25

namespace RectangularH3.OneSided.Many.Fifth

theorem fifth_gap_all {b : ℕ} (hs : Strict 4 b (b+7)) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) :=
  fifth_gap_iff_two.mpr
    ⟨Ternary.ternary_grid (by decide) Ternary.T4_17_24_verified,
     Ternary.ternary_grid (by decide) Ternary.T4_18_25_verified⟩ b hs

def CoversFifthGap (a b c : ℕ) : Prop := a=4 ∧ c=b+7

theorem covers_fifth_gap_grid {a b c : ℕ} (hs : Strict a b c) (h : CoversFifthGap a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,rfl⟩
  exact fifth_gap_all hs

#print axioms fifth_gap_all
#print axioms covers_fifth_gap_grid
end RectangularH3.OneSided.Many.Fifth
