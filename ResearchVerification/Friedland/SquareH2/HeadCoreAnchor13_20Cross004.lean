import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 7, (4 : Fin 7) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=11) data (4 : Fin 7) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross5 : ∀ c : Fin 7, (5 : Fin 7) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=11) data (5 : Fin 7) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross6 : ∀ c : Fin 7, (6 : Fin 7) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=11) data (6 : Fin 7) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20
