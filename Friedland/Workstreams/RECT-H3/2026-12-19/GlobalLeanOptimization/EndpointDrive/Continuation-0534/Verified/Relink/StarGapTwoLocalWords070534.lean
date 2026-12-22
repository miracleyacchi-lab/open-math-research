import StarGapTwoLocalData0534
import StarFastPacking0450
namespace RectangularH3.StarBlocks0338.GapTwoLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_07 (i : Fin 21) : W.at (336+i.val)=pack 8192 140 (entry R (336+i.val)) := by
  apply wide_input_fast
  revert i
  decide +kernel

#print axioms words_07
end RectangularH3.StarBlocks0338.GapTwoLocal
