import BandWindow0ExactData
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_row20AnChunk51 :
  (∑ k : Fin 5, win0A 20 (finProdFinEquiv ((1 : Fin 6),k)) *
    win0N (finProdFinEquiv ((1 : Fin 6),k)) 5) = 113 := by
  decide +kernel
#print axioms win0_row20AnChunk51
end RectangularH3.LowDeficit.BAND
