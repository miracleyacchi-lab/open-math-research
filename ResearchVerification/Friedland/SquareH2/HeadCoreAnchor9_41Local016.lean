import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local16 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=5) (k:=8) data (16 : Fin 18)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local17 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=5) (k:=8) data (17 : Fin 18)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
