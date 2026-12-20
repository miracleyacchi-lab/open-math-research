import BandWindow0Row21LaCornerScalar0
import BandWindow0Row21LaCornerScalar1
import BandWindow0Row21LaCornerScalar2
import BandWindow0Row21LaCornerScalar3
import BandWindow0Row21LaCornerScalar4
import BandWindow0Row21LaCornerScalar5
import BandWindow0Row21LaCornerScalar6
import BandWindow0Row21LaCornerScalar7
import BandWindow0Row21LaCornerScalar8
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_LA_corner6 (j : Fin 9) :
    (win0L * win0A) 21 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 6 j := by
  fin_cases j
  · exact win0_row21LaCornerScalar0
  · exact win0_row21LaCornerScalar1
  · exact win0_row21LaCornerScalar2
  · exact win0_row21LaCornerScalar3
  · exact win0_row21LaCornerScalar4
  · exact win0_row21LaCornerScalar5
  · exact win0_row21LaCornerScalar6
  · exact win0_row21LaCornerScalar7
  · exact win0_row21LaCornerScalar8
#print axioms win0_LA_corner6
end RectangularH3.LowDeficit.BAND
