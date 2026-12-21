import D8CoordFrame1522
import D8CoordPack1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
def row16to24 (i : Fin 8) : Fin 57 := ⟨16+i.val, by have := i.isLt; omega⟩
theorem words16to24 (i : Fin 8) :
    pack beta (List.ofFn (physicalNat (row16to24 i))) = word (row16to24 i) :=
  (show ∀ i : Fin 8, pack beta (List.ofFn (physicalNat (row16to24 i))) =
    word (row16to24 i) by decide +kernel) i
theorem packed16to24 (i : Fin 8) :
    (∑ k : Fin 57, u (row16to24 i) k * word k) =
    pack beta (List.ofFn (rhs (row16to24 i))) + 1009 * pack beta (List.ofFn (quo (row16to24 i))) :=
  (show ∀ i : Fin 8, (∑ k : Fin 57, u (row16to24 i) k * word k) =
    pack beta (List.ofFn (rhs (row16to24 i))) + 1009 * pack beta (List.ofFn (quo (row16to24 i))) by decide +kernel) i
#print axioms words16to24
#print axioms packed16to24

theorem pivot_formula16to24 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row16to24 i) (colEq (.inl q)) =
      if row16to24 i=q then 1 else 0 := by decide +kernel
theorem free_formula16to24 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row16to24 i) (colEq (.inr q)) =
      (1009 - topN (row16to24 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula16to24
#print axioms free_formula16to24

end RectangularH3.D8Coordinate1522
