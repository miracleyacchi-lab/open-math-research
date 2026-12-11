import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross12 : ∀ c : Fin 13, (12 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=6) data (12 : Fin 13) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
