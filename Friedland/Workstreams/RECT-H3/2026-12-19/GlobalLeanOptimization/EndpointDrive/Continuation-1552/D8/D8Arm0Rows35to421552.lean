import D8ArmData01552
namespace RectangularH3.D8Arm1552.M0
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row35to42 (i : Fin 7) : Fin 49 := ⟨35+i.val,by have := i.isLt; omega⟩
theorem original35to42 : ∀ (i : Fin 7) (k : Fin 57),
    physNat 0 (row35to42 i) k % 1009 = am (row35to42 i) k := by decide +kernel
theorem words35to42 : ∀ i : Fin 7, pack beta (List.ofFn (am (row35to42 i))) = aw (row35to42 i) := by decide +kernel
theorem packed35to42 : ∀ i : Fin 7, (∑ j : Fin 49, u (row35to42 i) j * aw j) =
    pack beta (List.ofFn (res (row35to42 i))) + 1009 * pack beta (List.ofFn (q (row35to42 i))) := by decide +kernel
theorem piv35to42 : ∀ (i : Fin 7) (j : Fin 49), res (row35to42 i) (ce (.inl j)) =
    if row35to42 i = j then 1 else 0 := by decide +kernel
theorem free35to42 : ∀ (i : Fin 7) (j : Fin 8), res (row35to42 i) (ce (.inr j)) =
    (1009 - htop (row35to42 i) j) % 1009 := by decide +kernel
#print axioms original35to42
#print axioms packed35to42

end RectangularH3.D8Arm1552.M0
