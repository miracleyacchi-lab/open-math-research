import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local12 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=14) data (12 : Fin 17)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local13 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=14) data (13 : Fin 17)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local14 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=14) data (14 : Fin 17)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local15 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=14) data (15 : Fin 17)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41
