import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 5, (4 : Fin 5) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=13) data (4 : Fin 5) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16
