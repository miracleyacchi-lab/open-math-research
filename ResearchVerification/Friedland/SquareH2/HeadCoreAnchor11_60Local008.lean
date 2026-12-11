import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local8 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (8 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local9 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (9 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local10 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (10 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local11 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (11 : Fin 27)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
