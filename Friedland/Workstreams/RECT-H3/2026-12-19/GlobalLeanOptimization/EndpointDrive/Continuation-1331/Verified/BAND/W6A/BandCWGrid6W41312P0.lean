import BandPilotWin0C9TapeJoined1248
import G29PackedProductRow
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
def cwCol6W41312 (j : Fin 4) : Fin 30 := ⟨6+j.val, by omega⟩
def cwW6W41312 (i : Fin 34) (j : Fin 4) : Nat :=
    (#[922,742,278,889,415,875,350,507,303,331,816,966,791,996,168,739,643,859,448,631,796,888,771,874,957,470,442,570,124,246,881,450,703,614,704,664,847,701,370,886,593,808,423,223,744,107,793,96,573,214,355,938,340,432,931,116,514,123,588,1004,980,572,949,712,106,785,99,678,212,343,57,317,75,752,463,464,824,238,554,284,345,455,626,73,104,967,557,445,224,6,559,636,684,527,368,660,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,673,0,0,0,0,673,0,0,0,0,673,0,0,0,0,673] : Array Nat).getD (i.val*4+j.val) 0
theorem cwW_physical6W41312P0 (i : Fin 17) (j : Fin 4) :
    win0WSmall (⟨0+i.val, by omega⟩ : Fin 34) (cwCol6W41312 j) =
      (cwW6W41312 ⟨0+i.val, by omega⟩ j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
#print axioms cwW_physical6W41312P0
end RectangularH3.LowDeficit.BAND
