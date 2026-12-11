import ResearchVerification.Friedland.SquareH2.OddHead11_16Check5

namespace ResearchVerification.Friedland.SquareH2.OddHead11_16

open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open scoped Nat BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stack_checked :
    CompactElimination1009.check (CompactElimination1009.ofMatrix stack)
      (identityTrace 396)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.OddHead11_16
