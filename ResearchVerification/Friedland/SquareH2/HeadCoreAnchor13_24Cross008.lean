import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross8 : ∀ c : Fin 9, (8 : Fin 9) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=10) data (8 : Fin 9) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24
