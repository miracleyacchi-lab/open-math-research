import StarEvenLocalData0411
import StarFastPacking0450
namespace RectangularH3.StarBlocks0338.EvenLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_09 (i : Fin 48) : W.at (432+i.val)=pack 8192 190 (entry R (432+i.val)) := by
  apply wide_input_fast
  revert i
  decide +kernel

#print axioms words_09
end RectangularH3.StarBlocks0338.EvenLocal
