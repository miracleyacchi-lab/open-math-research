import BandWin0K0Tail1031
import BandWin0K1Tail1031
import BandWin0K2Tail1031
import BandWindow0InitialSliceData
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem win0_K_unit_tail_1031 (s : Fin 3) (i j : Fin 10) :
    win0K s (Fin.natAdd 24 i) j = if i=j then 1 else 0 := by
  fin_cases s
  · exact win0_K0_tail_1031 i j
  · exact win0_K1_tail_1031 i j
  · exact win0_K2_tail_1031 i j

theorem win0_initialSliceFreeIdentity1031 (s : Fin 3) :
    (win0K s).submatrix (fun j => win0SliceSplit (.inr j)) id =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) := by
  apply Matrix.ext
  intro i j
  change win0K s (Fin.natAdd 24 i) j = (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) i j
  rw [Matrix.one_apply]
  exact win0_K_unit_tail_1031 s i j

#print axioms win0_K_unit_tail_1031
#print axioms win0_initialSliceFreeIdentity1031
end RectangularH3.LowDeficit.BAND
