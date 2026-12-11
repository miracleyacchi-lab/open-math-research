import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local12 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=15) data (12 : Fin 13)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
