import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local20 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (20 : Fin 21)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
