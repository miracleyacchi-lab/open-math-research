import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local20 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (20 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local21 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (21 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local22 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (22 : Fin 27)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local23 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data (23 : Fin 27)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
