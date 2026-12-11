import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross0 : ∀ c : Fin 12, (0 : Fin 12) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=9) data (0 : Fin 12) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross1 : ∀ c : Fin 12, (1 : Fin 12) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=9) data (1 : Fin 12) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross2 : ∀ c : Fin 12, (2 : Fin 12) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=9) data (2 : Fin 12) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross3 : ∀ c : Fin 12, (3 : Fin 12) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=9) data (3 : Fin 12) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30
