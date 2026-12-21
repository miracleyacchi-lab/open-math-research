import D8CoordFrame1522
import D8CoordPack1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
def row8to16 (i : Fin 8) : Fin 57 := ⟨8+i.val, by have := i.isLt; omega⟩
theorem words8to16 (i : Fin 8) :
    pack beta (List.ofFn (physicalNat (row8to16 i))) = word (row8to16 i) :=
  (show ∀ i : Fin 8, pack beta (List.ofFn (physicalNat (row8to16 i))) =
    word (row8to16 i) by decide +kernel) i
theorem packed8to16 (i : Fin 8) :
    (∑ k : Fin 57, u (row8to16 i) k * word k) =
    pack beta (List.ofFn (rhs (row8to16 i))) + 1009 * pack beta (List.ofFn (quo (row8to16 i))) :=
  (show ∀ i : Fin 8, (∑ k : Fin 57, u (row8to16 i) k * word k) =
    pack beta (List.ofFn (rhs (row8to16 i))) + 1009 * pack beta (List.ofFn (quo (row8to16 i))) by decide +kernel) i
#print axioms words8to16
#print axioms packed8to16

theorem pivot_formula8to16 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row8to16 i) (colEq (.inl q)) =
      if row8to16 i=q then 1 else 0 := by decide +kernel
theorem free_formula8to16 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row8to16 i) (colEq (.inr q)) =
      (1009 - topN (row8to16 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula8to16
#print axioms free_formula8to16

end RectangularH3.D8Coordinate1522
