import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local20 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (20 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local21 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (21 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local22 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (22 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local23 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (23 : Fin 40)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
