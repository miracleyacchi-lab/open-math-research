import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross24 : ∀ c : Fin 51, (24 : Fin 51) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data (24 : Fin 51) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross25 : ∀ c : Fin 51, (25 : Fin 51) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data (25 : Fin 51) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross26 : ∀ c : Fin 51, (26 : Fin 51) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data (26 : Fin 51) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross27 : ∀ c : Fin 51, (27 : Fin 51) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data (27 : Fin 51) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
