import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 12, (4 : Fin 12) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=4) data (4 : Fin 12) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross5 : ∀ c : Fin 12, (5 : Fin 12) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=4) data (5 : Fin 12) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross6 : ∀ c : Fin 12, (6 : Fin 12) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=4) data (6 : Fin 12) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross7 : ∀ c : Fin 12, (7 : Fin 12) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=4) data (7 : Fin 12) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28
