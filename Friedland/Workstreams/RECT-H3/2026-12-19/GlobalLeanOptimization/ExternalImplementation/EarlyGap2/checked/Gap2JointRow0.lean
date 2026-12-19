import Gap2JointData
namespace RectangularH3.Gap2Legacy
open Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
theorem row0 : ∀ j : Fin 61, (inverse * leading) 0 j = (1 : Matrix (Fin 61) (Fin 61) (ZMod 1009)) 0 j := by
  decide +kernel
#print axioms row0
end RectangularH3.Gap2Legacy
