import D8CoordData1522
import PackedMatMul1312
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
abbrev beta : Nat := 68719476736
theorem norm_handler1522 (i : Fin 57)
    (hw : ∀ k : Fin 57, pack beta (List.ofFn (physicalNat k)) = word k)
    (he : (∑ k : Fin 57, u i k * word k) =
      pack beta (List.ofFn (rhs i)) + 1009 * pack beta (List.ofFn (quo i))) (w : Fin 114) :
    (∑ k : Fin 57, (u i k : ZMod 1009) * physical k w) = (rhs i w : ZMod 1009) := by
  have hbound (v : Fin 114) : (∑ k : Fin 57, u i k * physicalNat k v) < beta := by
    calc
      _ ≤ ∑ _k : Fin 57, 1023 * (1023 * 1023) := by
        apply Finset.sum_le_sum
        intro k _
        have hu : u i k < 1024 := by unfold u; exact Nat.mod_lt _ (by decide)
        have hx : x k (cell v).2 < 1024 := by unfold x; exact Nat.mod_lt _ (by decide)
        have hy : y k (cell v).1 < 1024 := by unfold y; exact Nat.mod_lt _ (by decide)
        exact Nat.mul_le_mul (Nat.le_of_lt_succ hu)
          (Nat.mul_le_mul (Nat.le_of_lt_succ hy) (Nat.le_of_lt_succ hx))
      _ < beta := by decide +kernel
  have hp := zmod_product_row_of_exact_pack (by decide : 0 < beta) (u i)
    physicalNat (rhs i) (quo i) hbound
    (fun _ => Nat.mod_lt _ (by decide)) (fun k => by
      have hq : quo i k < 67108864 := Nat.mod_lt _ (by decide)
      have hr : rhs i k < 1009 := Nat.mod_lt _ (by decide)
      change _ < 68719476736
      omega)
    (by simpa only [hw] using he) w
  simpa only [physicalNat, physical, Nat.cast_mul] using hp
#print axioms norm_handler1522

end RectangularH3.D8Coordinate1522
