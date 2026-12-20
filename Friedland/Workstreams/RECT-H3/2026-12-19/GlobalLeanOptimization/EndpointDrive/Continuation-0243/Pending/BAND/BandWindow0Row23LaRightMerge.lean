import BandWindow0Row23LaRight01
import BandWindow0Row23LaRight23
import BandWindow0Row23LaRight4
namespace RectangularH3.LowDeficit.BAND
open Matrix
theorem win0_row23LaRight_split (j : Fin 5) : (win0L*win0A) 23 (Fin.natAdd 15 (Fin.natAdd 4 j) |> Fin.castLE (by decide)) = (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 8 (Fin.natAdd 4 j) := by
  fin_cases j
  · exact win0_row23LaRight01 0
  · exact win0_row23LaRight01 1
  · exact win0_row23LaRight23 0
  · exact win0_row23LaRight23 1
  · exact win0_row23LaRight4 0
#print axioms win0_row23LaRight_split
end RectangularH3.LowDeficit.BAND
