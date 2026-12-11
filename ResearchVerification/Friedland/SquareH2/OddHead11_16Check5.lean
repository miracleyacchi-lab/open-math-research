import ResearchVerification.Friedland.SquareH2.OddHead11_16Check4

namespace ResearchVerification.Friedland.SquareH2.OddHead11_16

open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open scoped Nat BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem border_checked (i : Fin 5) :
    CompactElimination1009.check
      (CompactElimination1009.ofMatrix (borderMinor (E i) rb)) []=true := by
  fin_cases i <;> decide +kernel

end ResearchVerification.Friedland.SquareH2.OddHead11_16
