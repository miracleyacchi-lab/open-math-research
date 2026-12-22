import StarGapTwoLocalData0534
import StarFastPacking0450
namespace RectangularH3.StarBlocks0338.GapTwoLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_02 (i : Fin 48) : W.at (96+i.val)=pack 8192 140 (entry R (96+i.val)) := by
  apply wide_input_fast
  revert i
  decide +kernel

#print axioms words_02
end RectangularH3.StarBlocks0338.GapTwoLocal
