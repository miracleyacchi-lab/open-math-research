import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross4 : ∀ c : Fin 18, (4 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (4 : Fin 18) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross5 : ∀ c : Fin 18, (5 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (5 : Fin 18) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross6 : ∀ c : Fin 18, (6 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (6 : Fin 18) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross7 : ∀ c : Fin 18, (7 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (7 : Fin 18) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
