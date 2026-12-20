import CenteredDivisibleCatalogue

namespace RectangularH3.Centered.FloorRoster.NewBand190

/-- This paired shape lies in the already proved divisible overlap;
it needs neither a packet mask nor a fresh capacity proof. -/
theorem exactGrid_25_76_190_band : GridSpan 25 76 190 (expected 25 76 190) :=
  Centered.DivisibleCatalogue.grid_of_checkRow (25,76,190) (by decide +kernel)

#print axioms exactGrid_25_76_190_band
end RectangularH3.Centered.FloorRoster.NewBand190
