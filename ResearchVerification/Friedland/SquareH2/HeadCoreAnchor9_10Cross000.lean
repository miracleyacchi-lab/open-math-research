import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross0 : ∀ c : Fin 3, (0 : Fin 3) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=7) data (0 : Fin 3) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross1 : ∀ c : Fin 3, (1 : Fin 3) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=7) data (1 : Fin 3) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross2 : ∀ c : Fin 3, (2 : Fin 3) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=7) data (2 : Fin 3) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10
