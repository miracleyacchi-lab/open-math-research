import BandWindow0PhysicalRow8CW00
import BandWindow0PhysicalRow8CW001
import BandWindow0PhysicalRow8CW002
import BandWindow0PhysicalRow8CW003
import BandWindow0PhysicalRow8CW004
import BandWindow0PhysicalRow8CW005
import BandWindow0PhysicalRow8CW006
import BandWindow0PhysicalRow8CW007
import BandWindow0PhysicalRow8CW008
import BandWindow0PhysicalRow8CW009
import BandWindow0PhysicalRow8CW010
import BandWindow0PhysicalRow8CW011
import BandWindow0PhysicalRow8CW012
import BandWindow0PhysicalRow8CW013
import BandWindow0PhysicalRow8CW014
import BandWindow0PhysicalRow8CW015
import BandWindow0PhysicalRow8CW016
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_CW_row8_col0 : (win0CArchived * win0WSmall) 8 (0:Fin 30) = win0A 8 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 17 × Fin 2 ≃ Fin 34), Fintype.sum_prod_type]
  let C : Fin 17 → ZMod 1009 := ![437, 924, 170, 1007, 371, 1007, 411, 22, 745, 370, 950, 542, 158, 0, 0, 0, 0]
  have hc (b : Fin 17) :
      (∑ k : Fin 2, win0CArchived 8 (finProdFinEquiv (b,k)) *
        win0WSmall (finProdFinEquiv (b,k)) 0) = C b := by
    fin_cases b
    · exact win0_CW_row8_col0_first_pair
    · exact win0_CW_row8_col0_pair1
    · exact win0_CW_row8_col0_pair2
    · exact win0_CW_row8_col0_pair3
    · exact win0_CW_row8_col0_pair4
    · exact win0_CW_row8_col0_pair5
    · exact win0_CW_row8_col0_pair6
    · exact win0_CW_row8_col0_pair7
    · exact win0_CW_row8_col0_pair8
    · exact win0_CW_row8_col0_pair9
    · exact win0_CW_row8_col0_pair10
    · exact win0_CW_row8_col0_pair11
    · exact win0_CW_row8_col0_pair12
    · exact win0_CW_row8_col0_pair13
    · exact win0_CW_row8_col0_pair14
    · exact win0_CW_row8_col0_pair15
    · exact win0_CW_row8_col0_pair16
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  have h : win0A 8 (0:Fin 30) = (51 : ZMod 1009) := rfl
  rw [h]
  decide +kernel
#print axioms win0_CW_row8_col0
end RectangularH3.LowDeficit.BAND
