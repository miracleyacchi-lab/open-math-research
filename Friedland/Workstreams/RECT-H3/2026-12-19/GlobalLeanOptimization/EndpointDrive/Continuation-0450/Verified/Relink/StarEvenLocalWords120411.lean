import StarEvenLocalData0411
import StarFastPacking0450
namespace RectangularH3.StarBlocks0338.EvenLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_12 (i : Fin 22) : W.at (576+i.val)=pack 8192 190 (entry R (576+i.val)) := by
  apply wide_input_fast
  revert i
  decide +kernel

#print axioms words_12
end RectangularH3.StarBlocks0338.EvenLocal
