import BandWindow0Row22LaRight01
import BandWindow0Row22LaRight23
import BandWindow0Row22LaRight4
namespace RectangularH3.LowDeficit.BAND
open Matrix
theorem win0_row22LaRight_split (j : Fin 5) : (win0L*win0A) 22 (Fin.natAdd 15 (Fin.natAdd 4 j) |> Fin.castLE (by decide)) = (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 7 (Fin.natAdd 4 j) := by
  fin_cases j
  · exact win0_row22LaRight01 0
  · exact win0_row22LaRight01 1
  · exact win0_row22LaRight23 0
  · exact win0_row22LaRight23 1
  · exact win0_row22LaRight4 0
#print axioms win0_row22LaRight_split
end RectangularH3.LowDeficit.BAND
