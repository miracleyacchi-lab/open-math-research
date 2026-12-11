import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local4 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=5) data (4 : Fin 7)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local5 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=5) data (5 : Fin 7)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local6 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=5) data (6 : Fin 7)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18
