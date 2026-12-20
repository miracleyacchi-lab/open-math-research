import BandWindow0ExactData
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_row20LaChunk00 :
  (∑ k : Fin 4, win0L 20 (finProdFinEquiv ((0 : Fin 6),k)) *
    win0A (finProdFinEquiv ((0 : Fin 6),k)) 15) = 628 := by
  decide +kernel
#print axioms win0_row20LaChunk00
end RectangularH3.LowDeficit.BAND
