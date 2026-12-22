import StarOddLocalData0338
namespace RectangularH3.StarBlocks0338.OddLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_03 (i : Fin 32) : W.at (144+i.val)=pack 8192 90 (entry R (144+i.val)) := by
  revert i
  decide +kernel

#print axioms words_03
end RectangularH3.StarBlocks0338.OddLocal
