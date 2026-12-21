import D8LinkedCoreRow02018
import D8LinkedSharedRows2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def altBeta2123 : Nat := 67108864
def altRep2123 (t : Fin 8) (i : Fin 57) (k : Fin 8) : Nat :=
  hnat (linkedAltPos1920 t) i k

theorem alt_entry_of_pack2123 (t : Fin 8) (i : Fin 9) (k : Fin 8) (r q : Fin 8 → Nat)
    (hr : ∀ k, r k < 1009) (hq : ∀ k, q k < 65536)
    (he : (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 t j)))
      = pack altBeta2123 (List.ofFn r) + 1009 * pack altBeta2123 (List.ofFn q)) :
    (linkedQ2018 * linkedAlt1920 t) i k = (r k : ZMod 1009) := by
  have hb (k : Fin 8) : (∑ j : Fin 57, linkedQNat1920 i j * altRep2123 t j k) < altBeta2123 := by
    calc
      _ ≤ ∑ _j : Fin 57, 1008 * 1008 := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
      _ < altBeta2123 := by decide +kernel
  rw [Matrix.mul_apply]
  exact zmod_product_row_of_exact_pack (p := 1009) (n := 8) (B := altBeta2123)
    (by decide) (linkedQNat1920 i) (altRep2123 t) r q hb hr
    (fun k => by have H := hr k; have H' := hq k; change _ < 67108864; omega) he k

#print axioms alt_entry_of_pack2123
end RectangularH3.D8Arm1552
