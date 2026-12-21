import D8CoordFrame1522
import D8CoordPack1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
def row24to32 (i : Fin 8) : Fin 57 := ⟨24+i.val, by have := i.isLt; omega⟩
theorem words24to32 (i : Fin 8) :
    pack beta (List.ofFn (physicalNat (row24to32 i))) = word (row24to32 i) :=
  (show ∀ i : Fin 8, pack beta (List.ofFn (physicalNat (row24to32 i))) =
    word (row24to32 i) by decide +kernel) i
theorem packed24to32 (i : Fin 8) :
    (∑ k : Fin 57, u (row24to32 i) k * word k) =
    pack beta (List.ofFn (rhs (row24to32 i))) + 1009 * pack beta (List.ofFn (quo (row24to32 i))) :=
  (show ∀ i : Fin 8, (∑ k : Fin 57, u (row24to32 i) k * word k) =
    pack beta (List.ofFn (rhs (row24to32 i))) + 1009 * pack beta (List.ofFn (quo (row24to32 i))) by decide +kernel) i
#print axioms words24to32
#print axioms packed24to32

theorem pivot_formula24to32 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row24to32 i) (colEq (.inl q)) =
      if row24to32 i=q then 1 else 0 := by decide +kernel
theorem free_formula24to32 :
    ∀ (i : Fin 8) (q : Fin 57), rhs (row24to32 i) (colEq (.inr q)) =
      (1009 - topN (row24to32 i) q) % 1009 := by decide +kernel
#print axioms pivot_formula24to32
#print axioms free_formula24to32

end RectangularH3.D8Coordinate1522
