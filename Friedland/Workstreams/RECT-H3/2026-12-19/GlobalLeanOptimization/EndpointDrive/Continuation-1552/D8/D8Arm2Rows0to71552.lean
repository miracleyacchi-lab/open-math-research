import D8ArmData21552
namespace RectangularH3.D8Arm1552.M2
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row0to7 (i : Fin 7) : Fin 49 := ⟨0+i.val,by have := i.isLt; omega⟩
theorem original0to7 : ∀ (i : Fin 7) (k : Fin 57),
    physNat 2 (row0to7 i) k % 1009 = am (row0to7 i) k := by decide +kernel
theorem words0to7 : ∀ i : Fin 7, pack beta (List.ofFn (am (row0to7 i))) = aw (row0to7 i) := by decide +kernel
theorem packed0to7 : ∀ i : Fin 7, (∑ j : Fin 49, u (row0to7 i) j * aw j) =
    pack beta (List.ofFn (res (row0to7 i))) + 1009 * pack beta (List.ofFn (q (row0to7 i))) := by decide +kernel
theorem piv0to7 : ∀ (i : Fin 7) (j : Fin 49), res (row0to7 i) (ce (.inl j)) =
    if row0to7 i = j then 1 else 0 := by decide +kernel
theorem free0to7 : ∀ (i : Fin 7) (j : Fin 8), res (row0to7 i) (ce (.inr j)) =
    (1009 - htop (row0to7 i) j) % 1009 := by decide +kernel
#print axioms original0to7
#print axioms packed0to7

end RectangularH3.D8Arm1552.M2
