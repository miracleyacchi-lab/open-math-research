import D8CoordFrame1522
import D8CoordBlock16to241522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem pivot_formula16to24 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row16to24 i) (colEq (.inl q)) =
      if row16to24 i=q then 1 else 0 := by decide +kernel
theorem free_formula16to24 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row16to24 i) (colEq (.inr q)) =
      (1009 - topN (row16to24 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula16to24
#print axioms free_formula16to24

end RectangularH3.D8Coordinate1522
