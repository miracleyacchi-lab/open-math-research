import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 20, (4 : Fin 20) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=5) data (4 : Fin 20) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross5 : ∀ c : Fin 20, (5 : Fin 20) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=5) data (5 : Fin 20) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross6 : ∀ c : Fin 20, (6 : Fin 20) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=5) data (6 : Fin 20) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross7 : ∀ c : Fin 20, (7 : Fin 20) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=5) data (7 : Fin 20) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45
