import D8CoordFrame1522
import D8CoordPack1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
def row40to48 (i : Fin 8) : Fin 57 := ⟨40+i.val, by have := i.isLt; omega⟩
theorem words40to48 (i : Fin 8) :
    pack beta (List.ofFn (physicalNat (row40to48 i))) = word (row40to48 i) :=
  (show ∀ i : Fin 8, pack beta (List.ofFn (physicalNat (row40to48 i))) =
    word (row40to48 i) by decide +kernel) i
theorem packed40to48 (i : Fin 8) :
    (∑ k : Fin 57, u (row40to48 i) k * word k) =
    pack beta (List.ofFn (rhs (row40to48 i))) + 1009 * pack beta (List.ofFn (quo (row40to48 i))) :=
  (show ∀ i : Fin 8, (∑ k : Fin 57, u (row40to48 i) k * word k) =
    pack beta (List.ofFn (rhs (row40to48 i))) + 1009 * pack beta (List.ofFn (quo (row40to48 i))) by decide +kernel) i
#print axioms words40to48
#print axioms packed40to48

theorem pivot_formula40to48 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row40to48 i) (colEq (.inl q)) =
      if row40to48 i=q then 1 else 0 := by decide +kernel
theorem free_formula40to48 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row40to48 i) (colEq (.inr q)) =
      (1009 - topN (row40to48 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula40to48
#print axioms free_formula40to48

end RectangularH3.D8Coordinate1522
