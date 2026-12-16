import ReducedSound
import RedGF2Data6_9_33
namespace RectangularH3.QuotientBinary
set_option maxHeartbeats 3000000 in
theorem grid_6_9_33 : GridSpan 6 9 33 (expected 6 9 33) :=
  reduced_grid (D := Q6_9_33_red) (a := 6) (b := 9) (c := 33) (e := 15) (r := 39) (by decide) Q6_9_33_old Q6_9_33_parts Q6_9_33_proj
#print axioms grid_6_9_33
end RectangularH3.QuotientBinary
