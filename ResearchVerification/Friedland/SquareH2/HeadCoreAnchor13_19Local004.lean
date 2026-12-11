import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local4 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=18) data (4 : Fin 6)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local5 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=18) data (5 : Fin 6)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19
