import FourthGapLarge
import FourthGapSmall

namespace RectangularH3.OneSided.Many.TailPlus.Fourth

theorem fourth_gap_all {b : ℕ} (hs : Strict 4 b (b+6)) :
    GridSpan 4 b (b+6) (expected 4 b (b+6)) := by
  by_cases h : 13≤b
  · exact fourth_gap_large b h
  · exact fourth_gap_small hs (by omega)

def CoversFourthGap (a b c : ℕ) : Prop := a=4 ∧ c=b+6

theorem covers_fourth_gap_grid {a b c : ℕ} (hs : Strict a b c) (h : CoversFourthGap a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,rfl⟩
  exact fourth_gap_all hs

#print axioms fourth_gap_all
#print axioms covers_fourth_gap_grid
end RectangularH3.OneSided.Many.TailPlus.Fourth
