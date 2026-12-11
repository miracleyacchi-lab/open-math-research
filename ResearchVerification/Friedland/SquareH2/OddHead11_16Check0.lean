import ResearchVerification.Friedland.SquareH2.OddHead11_16Input

namespace ResearchVerification.Friedland.SquareH2.OddHead11_16

open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open scoped Nat BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core_support : ∀ (i : Fin 322) q,modM A (cr i) (.inr q)=0 := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.OddHead11_16
