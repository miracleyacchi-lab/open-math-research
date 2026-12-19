import Gap2PackedShared
import Mathlib.Tactic.NormNum
namespace RectangularH3.Gap2Legacy
open Matrix
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem packed_row1 : ∀ j : Fin 61, (inverse * leading) 1 j =
    (1 : Matrix (Fin 61) (Fin 61) (ZMod 1009)) 1 j := by
  apply row_of_packed
  decide +kernel
#print axioms packed_row1
end RectangularH3.Gap2Legacy
