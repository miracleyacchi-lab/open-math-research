import FastGF2Data4_8_13
import FastGF2Data4_9_14
import FastBinaryTangent

namespace RectangularH3.OneSided.Many.TailPlus
open FastBinary

theorem seed_4_8_13 : GridSpan 4 8 13 (expected 4 8 13) :=
  binary_grid (by decide) F4_8_13_verified

theorem seed_4_9_14 : GridSpan 4 9 14 (expected 4 9 14) :=
  binary_grid (by decide) F4_9_14_verified

#print axioms seed_4_8_13
#print axioms seed_4_9_14
end RectangularH3.OneSided.Many.TailPlus
