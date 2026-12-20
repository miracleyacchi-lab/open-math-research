import BandWindow0ExactData
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_An_row17_split (j : Fin 6) : (win0A*win0N) 17 j = 0 := by
  fin_cases j <;> decide +kernel
theorem win0_LA_corner2 (j : Fin 9) :
    (win0L*win0A) 17 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 2 j := by
  fin_cases j <;> decide +kernel
#print axioms win0_An_row17_split
#print axioms win0_LA_corner2
end RectangularH3.LowDeficit.BAND
