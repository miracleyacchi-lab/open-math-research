import D8ArmData21552
namespace RectangularH3.D8Arm1552.M2
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row28to35 (i : Fin 7) : Fin 49 := ⟨28+i.val,by have := i.isLt; omega⟩
theorem original28to35 : ∀ (i : Fin 7) (k : Fin 57),
    physNat 2 (row28to35 i) k % 1009 = am (row28to35 i) k := by decide +kernel
theorem words28to35 : ∀ i : Fin 7, pack beta (List.ofFn (am (row28to35 i))) = aw (row28to35 i) := by decide +kernel
theorem packed28to35 : ∀ i : Fin 7, (∑ j : Fin 49, u (row28to35 i) j * aw j) =
    pack beta (List.ofFn (res (row28to35 i))) + 1009 * pack beta (List.ofFn (q (row28to35 i))) := by decide +kernel
theorem piv28to35 : ∀ (i : Fin 7) (j : Fin 49), res (row28to35 i) (ce (.inl j)) =
    if row28to35 i = j then 1 else 0 := by decide +kernel
theorem free28to35 : ∀ (i : Fin 7) (j : Fin 8), res (row28to35 i) (ce (.inr j)) =
    (1009 - htop (row28to35 i) j) % 1009 := by decide +kernel
#print axioms original28to35
#print axioms packed28to35

end RectangularH3.D8Arm1552.M2
