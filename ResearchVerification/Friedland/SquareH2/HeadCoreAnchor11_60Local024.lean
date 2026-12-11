import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local24 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (24 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local25 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (25 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local26 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (26 : Fin 27)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
