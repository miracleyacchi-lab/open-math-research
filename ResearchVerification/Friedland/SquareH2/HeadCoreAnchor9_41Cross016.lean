import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross16 : ∀ c : Fin 18, (16 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (16 : Fin 18) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross17 : ∀ c : Fin 18, (17 : Fin 18) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data (17 : Fin 18) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
