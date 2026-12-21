import GF2Data4_5_8
import BinaryTangent

namespace RectangularH3.Binary
theorem grid_4_5_8 : GridSpan 4 5 8 (expected 4 5 8) :=
  binary_grid (by decide) F4_5_8_verified
#print axioms grid_4_5_8
end RectangularH3.Binary
