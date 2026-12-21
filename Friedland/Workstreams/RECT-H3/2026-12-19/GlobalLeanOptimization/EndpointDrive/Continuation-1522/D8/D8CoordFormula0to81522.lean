import D8CoordFrame1522
import D8CoordBlock0to81522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem pivot_formula0to8 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row0to8 i) (colEq (.inl q)) =
      if row0to8 i=q then 1 else 0 := by decide +kernel
theorem free_formula0to8 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row0to8 i) (colEq (.inr q)) =
      (1009 - topN (row0to8 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula0to8
#print axioms free_formula0to8

end RectangularH3.D8Coordinate1522
