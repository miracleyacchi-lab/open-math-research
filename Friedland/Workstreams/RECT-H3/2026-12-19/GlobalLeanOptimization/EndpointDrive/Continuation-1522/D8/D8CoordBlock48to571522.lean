import D8CoordFrame1522
import D8CoordPack1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
def row48to57 (i : Fin 9) : Fin 57 := ⟨48+i.val, by have := i.isLt; omega⟩
theorem words48to57 (i : Fin 9) :
    pack beta (List.ofFn (physicalNat (row48to57 i))) = word (row48to57 i) :=
  (show ∀ i : Fin 9, pack beta (List.ofFn (physicalNat (row48to57 i))) =
    word (row48to57 i) by decide +kernel) i
theorem packed48to57 (i : Fin 9) :
    (∑ k : Fin 57, u (row48to57 i) k * word k) =
    pack beta (List.ofFn (rhs (row48to57 i))) + 1009 * pack beta (List.ofFn (quo (row48to57 i))) :=
  (show ∀ i : Fin 9, (∑ k : Fin 57, u (row48to57 i) k * word k) =
    pack beta (List.ofFn (rhs (row48to57 i))) + 1009 * pack beta (List.ofFn (quo (row48to57 i))) by decide +kernel) i
#print axioms words48to57
#print axioms packed48to57

theorem pivot_formula48to57 :
    ∀ (i : Fin 9) (q : Fin 57), rhs (row48to57 i) (colEq (.inl q)) =
      if row48to57 i=q then 1 else 0 := by decide +kernel
theorem free_formula48to57 :
    ∀ (i : Fin 9) (q : Fin 57), rhs (row48to57 i) (colEq (.inr q)) =
      (1009 - topN (row48to57 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula48to57
#print axioms free_formula48to57

end RectangularH3.D8Coordinate1522
