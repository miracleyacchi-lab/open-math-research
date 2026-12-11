import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local8 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=14) data (8 : Fin 17)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local9 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=14) data (9 : Fin 17)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local10 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=14) data (10 : Fin 17)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local11 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=14) data (11 : Fin 17)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41
