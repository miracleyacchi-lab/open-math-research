import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local8 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=6) data (8 : Fin 13)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local9 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=6) data (9 : Fin 13)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local10 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=6) data (10 : Fin 13)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local11 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=6) data (11 : Fin 13)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
