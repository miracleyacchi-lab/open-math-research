import BandWindow0PhysicalReadback
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_CW_row8_col0_pair15 :
  (∑ k : Fin 2, win0CArchived 8 (finProdFinEquiv ((15:Fin 17),k)) *
    win0WSmall (finProdFinEquiv ((15:Fin 17),k)) (0:Fin 30)) =
  0 := by decide +kernel
#print axioms win0_CW_row8_col0_pair15
end RectangularH3.LowDeficit.BAND
