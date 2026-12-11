import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local12 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=11) data (12 : Fin 15)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local13 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=11) data (13 : Fin 15)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local14 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=11) data (14 : Fin 15)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36
