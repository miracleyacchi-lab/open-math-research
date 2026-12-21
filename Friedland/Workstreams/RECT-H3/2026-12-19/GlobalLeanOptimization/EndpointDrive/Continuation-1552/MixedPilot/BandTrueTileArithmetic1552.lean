import BandTrueTileData1552

namespace RectangularH3.BandCoordinate.Mixed1522.TrueTile
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem rrb : ∀ j k, rr j k < 1009 := by decide +kernel
private theorem uub : ∀ i j, uu i j < 1009 := by decide +kernel
theorem arithmetic4 : ∀ (i k : Fin 4),
    (∑ j : Dt × Qt, (uu i j : ZMod 1009) * (rr j k : ZMod 1009)) =
      ((target4 i k : Nat) : ZMod 1009) := by
  refine zmod_matmul_of_exact_packed_rows1312 (B := 2^27) (p := 1009)
    (by decide) uu rr target4 qq ww ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · intro i k
    calc
      _ ≤ ∑ _ : Dt × Qt, 1008*1008 := Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul (by have := uub i j; omega) (by have := rrb j k; omega)
      _ < 2^27 := by decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms arithmetic4

end RectangularH3.BandCoordinate.Mixed1522.TrueTile
