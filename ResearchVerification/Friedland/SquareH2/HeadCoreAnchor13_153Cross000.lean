import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross0 : ∀ c : Fin 73, (0 : Fin 73) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=11) data (0 : Fin 73) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross1 : ∀ c : Fin 73, (1 : Fin 73) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=11) data (1 : Fin 73) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross2 : ∀ c : Fin 73, (2 : Fin 73) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=11) data (2 : Fin 73) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross3 : ∀ c : Fin 73, (3 : Fin 73) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=11) data (3 : Fin 73) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
