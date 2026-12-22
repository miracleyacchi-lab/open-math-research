import StarEvenCoreData0411
namespace RectangularH3.StarBlocks0338.EvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_01 (i : Fin 48) : W.at (48+i.val)=pack 8192 360 (entry R (48+i.val)) := by
  revert i
  decide +kernel

#print axioms words_01
end RectangularH3.StarBlocks0338.EvenCore
