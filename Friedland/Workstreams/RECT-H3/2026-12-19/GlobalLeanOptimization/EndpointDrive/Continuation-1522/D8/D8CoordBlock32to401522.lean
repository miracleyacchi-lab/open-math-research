import D8CoordFrame1522
import D8CoordPack1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
def row32to40 (i : Fin 8) : Fin 57 := ⟨32+i.val, by have := i.isLt; omega⟩
theorem words32to40 (i : Fin 8) :
    pack beta (List.ofFn (physicalNat (row32to40 i))) = word (row32to40 i) :=
  (show ∀ i : Fin 8, pack beta (List.ofFn (physicalNat (row32to40 i))) =
    word (row32to40 i) by decide +kernel) i
theorem packed32to40 (i : Fin 8) :
    (∑ k : Fin 57, u (row32to40 i) k * word k) =
    pack beta (List.ofFn (rhs (row32to40 i))) + 1009 * pack beta (List.ofFn (quo (row32to40 i))) :=
  (show ∀ i : Fin 8, (∑ k : Fin 57, u (row32to40 i) k * word k) =
    pack beta (List.ofFn (rhs (row32to40 i))) + 1009 * pack beta (List.ofFn (quo (row32to40 i))) by decide +kernel) i
#print axioms words32to40
#print axioms packed32to40

theorem pivot_formula32to40 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row32to40 i) (colEq (.inl q)) =
      if row32to40 i=q then 1 else 0 := by decide +kernel
theorem free_formula32to40 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row32to40 i) (colEq (.inr q)) =
      (1009 - topN (row32to40 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula32to40
#print axioms free_formula32to40

end RectangularH3.D8Coordinate1522
