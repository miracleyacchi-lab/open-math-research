import BandPilotWin0C9TapeJoined1248
import G29PackedProductRow
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
def cwCol2W41312 (j : Fin 4) : Fin 30 := ⟨2+j.val, by omega⟩
def cwW2W41312 (i : Fin 34) (j : Fin 4) : Nat :=
    (#[969,772,785,36,311,621,936,933,866,700,819,383,782,906,420,354,514,306,588,253,450,406,551,113,539,916,192,310,891,463,811,830,635,94,237,528,365,305,82,93,124,801,355,690,978,434,342,504,748,242,188,298,1002,421,579,160,295,240,469,320,651,908,607,692,606,687,121,966,738,97,720,261,329,269,535,438,158,679,47,602,724,47,278,53,618,221,426,557,911,132,901,588,976,731,513,860,0,0,0,0,0,0,0,0,673,0,0,0,0,673,0,0,0,0,673,0,0,0,0,673,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : Array Nat).getD (i.val*4+j.val) 0
theorem cwW_physical2W41312P0 (i : Fin 17) (j : Fin 4) :
    win0WSmall (⟨0+i.val, by omega⟩ : Fin 34) (cwCol2W41312 j) =
      (cwW2W41312 ⟨0+i.val, by omega⟩ j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
#print axioms cwW_physical2W41312P0
end RectangularH3.LowDeficit.BAND
