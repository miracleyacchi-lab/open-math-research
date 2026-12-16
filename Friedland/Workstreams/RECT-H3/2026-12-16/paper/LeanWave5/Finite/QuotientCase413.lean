import QuotientSound
import QuotGF2Data4_9_13
namespace RectangularH3.QuotientBinary
theorem grid_4_9_13 : GridSpan 4 9 13 (expected 4 9 13) :=
  quotient_grid (by decide) Q4_9_13_old Q4_9_13_proj
#print axioms grid_4_9_13
end RectangularH3.QuotientBinary
