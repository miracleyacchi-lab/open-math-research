import FastBinaryTangent
import FastGF2Data9_9_19

namespace RectangularH3.Binary

/-- Only the archived binary point used at the third gap is imported.
The other sixteen points of the Wave7 aggregate are not rechecked. -/
theorem grid_third_9_9_108 : GridSpan 9 9 (9+9+1) (expected 9 9 (9+9+1)) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_19_verified

#print axioms grid_third_9_9_108
end RectangularH3.Binary
