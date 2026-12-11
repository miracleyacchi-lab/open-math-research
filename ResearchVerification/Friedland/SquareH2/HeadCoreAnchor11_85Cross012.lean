import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross12 : ∀ c : Fin 40, (12 : Fin 40) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=4) data (12 : Fin 40) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross13 : ∀ c : Fin 40, (13 : Fin 40) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=4) data (13 : Fin 40) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross14 : ∀ c : Fin 40, (14 : Fin 40) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=4) data (14 : Fin 40) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross15 : ∀ c : Fin 40, (15 : Fin 40) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=4) data (15 : Fin 40) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
