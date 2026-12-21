import BandCWGrid0W21312P0
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
theorem cwW_physical0W21312P1 (i : Fin 17) (j : Fin 2) :
    win0WSmall (⟨17+i.val, by omega⟩ : Fin 34) (cwCol0W21312 j) =
      (cwW0W21312 ⟨17+i.val, by omega⟩ j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
#print axioms cwW_physical0W21312P1
end RectangularH3.LowDeficit.BAND
