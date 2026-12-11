import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local12 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (12 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local13 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (13 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local14 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (14 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local15 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (15 : Fin 27)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
