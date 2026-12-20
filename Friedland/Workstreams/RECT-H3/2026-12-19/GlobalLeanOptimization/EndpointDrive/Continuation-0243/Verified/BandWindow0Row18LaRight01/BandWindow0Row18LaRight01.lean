import BandWindow0ExactData
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_row18LaRight01 (j : Fin 2) : (win0L*win0A) 18 (Fin.natAdd 15 (Fin.natAdd 4 (Fin.castLE (by decide : 2≤5) j)) |> Fin.castLE (by decide)) = (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 3 (Fin.natAdd 4 (Fin.castLE (by decide : 2≤5) j)) := by
  fin_cases j <;> decide +kernel
#print axioms win0_row18LaRight01
end RectangularH3.LowDeficit.BAND
