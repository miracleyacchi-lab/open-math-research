import Paired4_10_20Data
namespace RectangularH3.Ternary.Paired4_10_20
open Binary (slot checkRange)
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 8192

theorem plane0 : checkRange (fun j => checkRange (fun k =>
    accum (block D 4 10 20 0 j k) 25 == (2^(slot 10 20 0 j k), 0)) 20) 10 = true := by
  rfl

#print axioms plane0
end RectangularH3.Ternary.Paired4_10_20
