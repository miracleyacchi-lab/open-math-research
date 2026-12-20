import BandWindow0ExactData
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_row20AnChunk50 :
  (∑ k : Fin 5, win0A 20 (finProdFinEquiv ((0 : Fin 6),k)) *
    win0N (finProdFinEquiv ((0 : Fin 6),k)) 5) = 607 := by
  decide +kernel
#print axioms win0_row20AnChunk50
end RectangularH3.LowDeficit.BAND
