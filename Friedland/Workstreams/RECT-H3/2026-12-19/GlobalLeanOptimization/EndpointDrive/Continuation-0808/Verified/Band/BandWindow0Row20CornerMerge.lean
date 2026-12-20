import BandWindow0Row20LaCornerScalar0
import BandWindow0Row20LaCornerScalar1
import BandWindow0Row20LaCornerScalar2
import BandWindow0Row20LaCornerScalar3
import BandWindow0Row20LaCornerScalar4
import BandWindow0Row20LaCornerScalar5
import BandWindow0Row20LaCornerScalar6
import BandWindow0Row20LaCornerScalar7
import BandWindow0Row20LaCornerScalar8
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_LA_corner5 (j : Fin 9) :
    (win0L * win0A) 20 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 5 j := by
  fin_cases j
  · exact win0_row20LaCornerScalar0
  · exact win0_row20LaCornerScalar1
  · exact win0_row20LaCornerScalar2
  · exact win0_row20LaCornerScalar3
  · exact win0_row20LaCornerScalar4
  · exact win0_row20LaCornerScalar5
  · exact win0_row20LaCornerScalar6
  · exact win0_row20LaCornerScalar7
  · exact win0_row20LaCornerScalar8
#print axioms win0_LA_corner5
end RectangularH3.LowDeficit.BAND
