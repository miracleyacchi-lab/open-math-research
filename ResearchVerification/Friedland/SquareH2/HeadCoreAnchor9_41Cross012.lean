import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross12 : ∀ c : Fin 18, (12 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (12 : Fin 18) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross13 : ∀ c : Fin 18, (13 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (13 : Fin 18) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross14 : ∀ c : Fin 18, (14 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (14 : Fin 18) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross15 : ∀ c : Fin 18, (15 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (15 : Fin 18) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
