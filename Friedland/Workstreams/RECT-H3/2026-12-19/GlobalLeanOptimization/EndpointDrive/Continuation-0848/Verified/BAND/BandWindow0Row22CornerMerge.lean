import BandWindow0Row22LaCornerScalar0
import BandWindow0Row22LaCornerScalar1
import BandWindow0Row22LaCornerScalar2
import BandWindow0Row22LaCornerScalar3
import BandWindow0Row22LaCornerScalar4
import BandWindow0Row22LaCornerScalar5
import BandWindow0Row22LaCornerScalar6
import BandWindow0Row22LaCornerScalar7
import BandWindow0Row22LaCornerScalar8
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_LA_corner7 (j : Fin 9) :
    (win0L * win0A) 22 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 7 j := by
  fin_cases j
  · exact win0_row22LaCornerScalar0
  · exact win0_row22LaCornerScalar1
  · exact win0_row22LaCornerScalar2
  · exact win0_row22LaCornerScalar3
  · exact win0_row22LaCornerScalar4
  · exact win0_row22LaCornerScalar5
  · exact win0_row22LaCornerScalar6
  · exact win0_row22LaCornerScalar7
  · exact win0_row22LaCornerScalar8
#print axioms win0_LA_corner7
end RectangularH3.LowDeficit.BAND
