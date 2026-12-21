import D8ArmData01552
namespace RectangularH3.D8Arm1552.M0
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row42to49 (i : Fin 7) : Fin 49 := ⟨42+i.val,by have := i.isLt; omega⟩
theorem original42to49 : ∀ (i : Fin 7) (k : Fin 57),
    physNat 0 (row42to49 i) k % 1009 = am (row42to49 i) k := by decide +kernel
theorem words42to49 : ∀ i : Fin 7, pack beta (List.ofFn (am (row42to49 i))) = aw (row42to49 i) := by decide +kernel
theorem packed42to49 : ∀ i : Fin 7, (∑ j : Fin 49, u (row42to49 i) j * aw j) =
    pack beta (List.ofFn (res (row42to49 i))) + 1009 * pack beta (List.ofFn (q (row42to49 i))) := by decide +kernel
theorem piv42to49 : ∀ (i : Fin 7) (j : Fin 49), res (row42to49 i) (ce (.inl j)) =
    if row42to49 i = j then 1 else 0 := by decide +kernel
theorem free42to49 : ∀ (i : Fin 7) (j : Fin 8), res (row42to49 i) (ce (.inr j)) =
    (1009 - htop (row42to49 i) j) % 1009 := by decide +kernel
#print axioms original42to49
#print axioms packed42to49

end RectangularH3.D8Arm1552.M0
