import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_15Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_15
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 5, (4 : Fin 5) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=10) data (4 : Fin 5) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_15
