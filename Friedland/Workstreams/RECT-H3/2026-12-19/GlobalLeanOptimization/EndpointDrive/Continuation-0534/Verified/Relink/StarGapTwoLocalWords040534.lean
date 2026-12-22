import StarGapTwoLocalData0534
import StarFastPacking0450
namespace RectangularH3.StarBlocks0338.GapTwoLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_04 (i : Fin 48) : W.at (192+i.val)=pack 8192 140 (entry R (192+i.val)) := by
  apply wide_input_fast
  revert i
  decide +kernel

#print axioms words_04
end RectangularH3.StarBlocks0338.GapTwoLocal
