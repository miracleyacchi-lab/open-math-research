import D8ArmData21552
namespace RectangularH3.D8Arm1552.M2
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row21to28 (i : Fin 7) : Fin 49 := ⟨21+i.val,by have := i.isLt; omega⟩
theorem original21to28 : ∀ (i : Fin 7) (k : Fin 57),
    physNat 2 (row21to28 i) k % 1009 = am (row21to28 i) k := by decide +kernel
theorem words21to28 : ∀ i : Fin 7, pack beta (List.ofFn (am (row21to28 i))) = aw (row21to28 i) := by decide +kernel
theorem packed21to28 : ∀ i : Fin 7, (∑ j : Fin 49, u (row21to28 i) j * aw j) =
    pack beta (List.ofFn (res (row21to28 i))) + 1009 * pack beta (List.ofFn (q (row21to28 i))) := by decide +kernel
theorem piv21to28 : ∀ (i : Fin 7) (j : Fin 49), res (row21to28 i) (ce (.inl j)) =
    if row21to28 i = j then 1 else 0 := by decide +kernel
theorem free21to28 : ∀ (i : Fin 7) (j : Fin 8), res (row21to28 i) (ce (.inr j)) =
    (1009 - htop (row21to28 i) j) % 1009 := by decide +kernel
#print axioms original21to28
#print axioms packed21to28

end RectangularH3.D8Arm1552.M2
