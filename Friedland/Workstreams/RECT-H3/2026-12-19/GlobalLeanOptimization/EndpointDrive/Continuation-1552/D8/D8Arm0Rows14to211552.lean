import D8ArmData01552
namespace RectangularH3.D8Arm1552.M0
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row14to21 (i : Fin 7) : Fin 49 := ⟨14+i.val,by have := i.isLt; omega⟩
theorem original14to21 : ∀ (i : Fin 7) (k : Fin 57),
    physNat 0 (row14to21 i) k % 1009 = am (row14to21 i) k := by decide +kernel
theorem words14to21 : ∀ i : Fin 7, pack beta (List.ofFn (am (row14to21 i))) = aw (row14to21 i) := by decide +kernel
theorem packed14to21 : ∀ i : Fin 7, (∑ j : Fin 49, u (row14to21 i) j * aw j) =
    pack beta (List.ofFn (res (row14to21 i))) + 1009 * pack beta (List.ofFn (q (row14to21 i))) := by decide +kernel
theorem piv14to21 : ∀ (i : Fin 7) (j : Fin 49), res (row14to21 i) (ce (.inl j)) =
    if row14to21 i = j then 1 else 0 := by decide +kernel
theorem free14to21 : ∀ (i : Fin 7) (j : Fin 8), res (row14to21 i) (ce (.inr j)) =
    (1009 - htop (row14to21 i) j) % 1009 := by decide +kernel
#print axioms original14to21
#print axioms packed14to21

end RectangularH3.D8Arm1552.M0
