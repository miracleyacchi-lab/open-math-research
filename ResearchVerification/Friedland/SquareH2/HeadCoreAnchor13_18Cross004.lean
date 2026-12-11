import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 6, (4 : Fin 6) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=12) data (4 : Fin 6) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross5 : ∀ c : Fin 6, (5 : Fin 6) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=12) data (5 : Fin 6) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18
