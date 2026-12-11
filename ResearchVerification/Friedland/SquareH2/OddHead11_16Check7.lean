import ResearchVerification.Friedland.SquareH2.OddHead11_16Check6

namespace ResearchVerification.Friedland.SquareH2.OddHead11_16

open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open scoped Nat BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross_checked (i : Fin 20) :
    CompactElimination1009.check (CompactElimination1009.ofMatrix (crossMatrix A xr i))
      (identityTrace 44)=true := by
  fin_cases i <;> decide +kernel

end ResearchVerification.Friedland.SquareH2.OddHead11_16
