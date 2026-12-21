import BandPilotWin0C9TapeJoined1248
import G29PackedProductRow
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
def cwCol0W21312 (j : Fin 2) : Fin 30 := ⟨0+j.val, by omega⟩
def cwW0W21312 (i : Fin 34) (j : Fin 2) : Nat :=
    (#[872,370,864,279,692,803,75,702,645,284,14,432,404,719,810,1000,180,439,307,75,595,869,703,77,613,5,959,839,182,695,828,909,869,295,658,654,334,758,731,334,984,922,751,606,291,556,5,546,673,0,0,673,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : Array Nat).getD (i.val*2+j.val) 0
theorem cwW_physical0W21312P0 (i : Fin 17) (j : Fin 2) :
    win0WSmall (⟨0+i.val, by omega⟩ : Fin 34) (cwCol0W21312 j) =
      (cwW0W21312 ⟨0+i.val, by omega⟩ j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
#print axioms cwW_physical0W21312P0
end RectangularH3.LowDeficit.BAND
