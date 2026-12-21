import BandCWGrid6W41312P0
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
theorem cwW_physical6W41312P1Hi (i : Fin 9) (j : Fin 4) :
    win0WSmall (⟨25+i.val, by omega⟩ : Fin 34) (cwCol6W41312 j) =
      (cwW6W41312 ⟨25+i.val, by omega⟩ j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
#print axioms cwW_physical6W41312P1Hi
end RectangularH3.LowDeficit.BAND
