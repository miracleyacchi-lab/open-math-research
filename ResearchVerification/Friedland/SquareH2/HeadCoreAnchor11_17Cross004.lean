import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 6, (4 : Fin 6) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=8) data (4 : Fin 6) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross5 : ∀ c : Fin 6, (5 : Fin 6) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=8) data (5 : Fin 6) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17
