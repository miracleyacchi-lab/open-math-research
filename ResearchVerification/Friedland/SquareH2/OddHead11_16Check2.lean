import ResearchVerification.Friedland.SquareH2.OddHead11_16Check1

namespace ResearchVerification.Friedland.SquareH2.OddHead11_16

open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open scoped Nat BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem head_cross_support : ∀ (i : Fin 5) (u : Fin 353)
    (j : Fin 20) (k : Fin 44),modM A (lr i u) (.inr (.inr (j,k)))=0 := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.OddHead11_16
