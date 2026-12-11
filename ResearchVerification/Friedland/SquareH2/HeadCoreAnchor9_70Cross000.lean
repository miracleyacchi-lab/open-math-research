import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross0 : ∀ c : Fin 33, (0 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (0 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross1 : ∀ c : Fin 33, (1 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (1 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross2 : ∀ c : Fin 33, (2 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (2 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross3 : ∀ c : Fin 33, (3 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (3 : Fin 33) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
