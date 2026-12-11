import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross0 : ∀ c : Fin 17, (0 : Fin 17) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=14) data (0 : Fin 17) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross1 : ∀ c : Fin 17, (1 : Fin 17) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=14) data (1 : Fin 17) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross2 : ∀ c : Fin 17, (2 : Fin 17) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=14) data (2 : Fin 17) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross3 : ∀ c : Fin 17, (3 : Fin 17) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=14) data (3 : Fin 17) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41
