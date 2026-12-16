import QuotientSound
import QuotGF2Data6_9_33
namespace RectangularH3.QuotientBinary
theorem quotient_grid_6_9_33 : GridSpan 6 9 33 (expected 6 9 33) :=
  quotient_grid (by decide) Q6_9_33_old Q6_9_33_proj
#print axioms quotient_grid_6_9_33
end RectangularH3.QuotientBinary
