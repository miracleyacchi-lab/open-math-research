import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 5, (4 : Fin 5) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=19) data (4 : Fin 5) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17
