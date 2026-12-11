import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local4 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=13) data (4 : Fin 5)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16
