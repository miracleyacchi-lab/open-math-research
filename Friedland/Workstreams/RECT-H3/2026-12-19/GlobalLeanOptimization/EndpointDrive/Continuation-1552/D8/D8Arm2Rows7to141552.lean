import D8ArmData21552
namespace RectangularH3.D8Arm1552.M2
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row7to14 (i : Fin 7) : Fin 49 := ⟨7+i.val,by have := i.isLt; omega⟩
theorem original7to14 : ∀ (i : Fin 7) (k : Fin 57),
    physNat 2 (row7to14 i) k % 1009 = am (row7to14 i) k := by decide +kernel
theorem words7to14 : ∀ i : Fin 7, pack beta (List.ofFn (am (row7to14 i))) = aw (row7to14 i) := by decide +kernel
theorem packed7to14 : ∀ i : Fin 7, (∑ j : Fin 49, u (row7to14 i) j * aw j) =
    pack beta (List.ofFn (res (row7to14 i))) + 1009 * pack beta (List.ofFn (q (row7to14 i))) := by decide +kernel
theorem piv7to14 : ∀ (i : Fin 7) (j : Fin 49), res (row7to14 i) (ce (.inl j)) =
    if row7to14 i = j then 1 else 0 := by decide +kernel
theorem free7to14 : ∀ (i : Fin 7) (j : Fin 8), res (row7to14 i) (ce (.inr j)) =
    (1009 - htop (row7to14 i) j) % 1009 := by decide +kernel
#print axioms original7to14
#print axioms packed7to14

end RectangularH3.D8Arm1552.M2
