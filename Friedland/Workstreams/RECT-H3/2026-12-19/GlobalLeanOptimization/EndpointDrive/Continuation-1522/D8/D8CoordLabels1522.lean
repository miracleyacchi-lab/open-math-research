import D8CoordRoster1522
import D8GaleRepresentatives1353
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Case3aD8Gale in
theorem big_mark1522 (j : I8) : labelEquiv (.inr (finSumFinEquiv j)) = e8 j := by
  exact (show ∀ j : I8, labelEquiv (.inr (finSumFinEquiv j)) = e8 j by decide +kernel) j
open RectangularH3.Case3aD8Gale in
theorem small_mark1522 (j : I2) :
    labelEquiv (.inr ((finSumFinEquiv j).castLE (by decide))) = e2 j := by
  exact (show ∀ j : I2, labelEquiv (.inr ((finSumFinEquiv j).castLE (by decide))) = e2 j by decide +kernel) j
#print axioms big_mark1522
#print axioms small_mark1522

end RectangularH3.D8Coordinate1522
