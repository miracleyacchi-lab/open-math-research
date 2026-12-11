import ResearchVerification.Friedland.SquareH2.OddHead11_16Check2

namespace ResearchVerification.Friedland.SquareH2.OddHead11_16

open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open scoped Nat BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross_support : ∀ (i : Fin 20) (u : Fin 44)
    (j : Fin 20) (k : Fin 44),j≠i → modM A (xr i u) (.inr (.inr (j,k)))=0 := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.OddHead11_16
