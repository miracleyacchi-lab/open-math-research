import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross0 : ∀ c : Fin 13, (0 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data (0 : Fin 13) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross1 : ∀ c : Fin 13, (1 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data (1 : Fin 13) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross2 : ∀ c : Fin 13, (2 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data (2 : Fin 13) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross3 : ∀ c : Fin 13, (3 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data (3 : Fin 13) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
