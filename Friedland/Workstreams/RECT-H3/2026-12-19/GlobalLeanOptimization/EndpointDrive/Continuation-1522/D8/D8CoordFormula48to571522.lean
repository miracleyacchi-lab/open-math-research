import D8CoordFrame1522
import D8CoordBlock48to571522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem pivot_formula48to57 :
    ∀ (i : Fin 9) (q : Fin 57), rhs (row48to57 i) (colEq (.inl q)) =
      if row48to57 i=q then 1 else 0 := by decide +kernel
theorem free_formula48to57 :
    ∀ (i : Fin 9) (q : Fin 57), rhs (row48to57 i) (colEq (.inr q)) =
      (1009 - topN (row48to57 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula48to57
#print axioms free_formula48to57

end RectangularH3.D8Coordinate1522
