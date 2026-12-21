import D8CoordPack1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
def row0to8 (i : Fin 8) : Fin 57 := ⟨0+i.val, by have := i.isLt; omega⟩
theorem words0to8 (i : Fin 8) :
    pack beta (List.ofFn (physicalNat (row0to8 i))) = word (row0to8 i) :=
  (show ∀ i : Fin 8, pack beta (List.ofFn (physicalNat (row0to8 i))) =
    word (row0to8 i) by decide +kernel) i
theorem packed0to8 (i : Fin 8) :
    (∑ k : Fin 57, u (row0to8 i) k * word k) =
    pack beta (List.ofFn (rhs (row0to8 i))) + 1009 * pack beta (List.ofFn (quo (row0to8 i))) :=
  (show ∀ i : Fin 8, (∑ k : Fin 57, u (row0to8 i) k * word k) =
    pack beta (List.ofFn (rhs (row0to8 i))) + 1009 * pack beta (List.ofFn (quo (row0to8 i))) by decide +kernel) i
#print axioms words0to8
#print axioms packed0to8

end RectangularH3.D8Coordinate1522
