import BandWindow0Row23LaCornerScalar0
import BandWindow0Row23LaCornerScalar1
import BandWindow0Row23LaCornerScalar2
import BandWindow0Row23LaCornerScalar3
import BandWindow0Row23LaCornerScalar4
import BandWindow0Row23LaCornerScalar5
import BandWindow0Row23LaCornerScalar6
import BandWindow0Row23LaCornerScalar7
import BandWindow0Row23LaCornerScalar8
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_LA_corner8 (j : Fin 9) :
    (win0L * win0A) 23 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 8 j := by
  fin_cases j
  · exact win0_row23LaCornerScalar0
  · exact win0_row23LaCornerScalar1
  · exact win0_row23LaCornerScalar2
  · exact win0_row23LaCornerScalar3
  · exact win0_row23LaCornerScalar4
  · exact win0_row23LaCornerScalar5
  · exact win0_row23LaCornerScalar6
  · exact win0_row23LaCornerScalar7
  · exact win0_row23LaCornerScalar8
#print axioms win0_LA_corner8
end RectangularH3.LowDeficit.BAND
