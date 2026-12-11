import ResearchVerification.Friedland.SquareH2.OddLiteral11_12Input

namespace ResearchVerification.Friedland.SquareH2.OddLiteral11_12

open Matrix GroupedCollisionGlue
open scoped Nat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : TransposeMinor1009.check minor=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.OddLiteral11_12
