import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross12 : ∀ c : Fin 33, (12 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (12 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross13 : ∀ c : Fin 33, (13 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (13 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross14 : ∀ c : Fin 33, (14 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (14 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross15 : ∀ c : Fin 33, (15 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (15 : Fin 33) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
