import BandWindow0ExactData
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_An_row20_split (j : Fin 6) : (win0A*win0N) 20 j = 0 := by
  fin_cases j <;> decide +kernel
theorem win0_LA_corner5 (j : Fin 9) :
    (win0L*win0A) 20 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 5 j := by
  fin_cases j <;> decide +kernel
#print axioms win0_An_row20_split
#print axioms win0_LA_corner5
end RectangularH3.LowDeficit.BAND
