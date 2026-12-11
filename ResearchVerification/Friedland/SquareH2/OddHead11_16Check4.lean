import ResearchVerification.Friedland.SquareH2.OddHead11_16Check3

namespace ResearchVerification.Friedland.SquareH2.OddHead11_16

open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open scoped Nat BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem residual_zero (i : Fin 5) :
    ∀ (u : Fin 45) (j : Fin 308),RectangularReplay1009.entry (E i) (rr u)
      (finSumFinEquiv (.inl j)) % 1009=0 := by
  fin_cases i <;> decide +kernel

end ResearchVerification.Friedland.SquareH2.OddHead11_16
