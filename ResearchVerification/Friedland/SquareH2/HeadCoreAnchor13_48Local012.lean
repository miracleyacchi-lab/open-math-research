import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local12 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (12 : Fin 21)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local13 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (13 : Fin 21)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local14 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (14 : Fin 21)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local15 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (15 : Fin 21)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
