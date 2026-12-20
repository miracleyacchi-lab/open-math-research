import BandWindow0ExactData
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_An_row13 (j : Fin 6) : (win0A*win0N) 13 j = 0 := by
  fin_cases j <;> decide +kernel
theorem win0_LA_row13 (j : Fin 24) :
    (win0L*win0A) 13 (Fin.castLE (by decide) j) =
      (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) 13 j := by
  fin_cases j <;> decide +kernel
end RectangularH3.LowDeficit.BAND
