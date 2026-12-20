import CenteredDivisibleCatalogue
import CenteredPaired201Selection
import CenteredPaired202Selection
import CenteredPaired204Endpoint
import CenteredPaired205Selection
import CenteredPaired206Selection
import CenteredPaired207Selection

namespace RectangularH3.Centered.FloorRoster

theorem paired_26_width103_200_207 (c : ℕ) (hl : 200 ≤ c) (hu : c ≤ 207) :
    GridSpan 26 103 c (expected 26 103 c) := by
  rcases (show c=200 ∨ c=201 ∨ c=202 ∨ c=203 ∨ c=204 ∨ c=205 ∨ c=206 ∨ c=207 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (26,103,200) (by decide +kernel)
  · exact NewBand26_103_201.exactGrid_26_103_201_band
  · exact NewBand26_103_202.exactGrid_26_103_202_band
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (26,103,203) (by decide +kernel)
  · exact NewBand26_103_204.exactGrid_26_103_204_band
  · exact NewBand26_103_205.exactGrid_26_103_205_band
  · exact NewBand26_103_206.exactGrid_26_103_206_band
  · exact NewBand26_103_207.exactGrid_26_103_207_band

#print axioms paired_26_width103_200_207
end RectangularH3.Centered.FloorRoster
